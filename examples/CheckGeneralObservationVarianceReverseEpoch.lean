import FormalSLT.PACBayes.GeneralObservationVarianceReverseEpoch
import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Checks for the general-law reverse-Bessel epoch bound

The observation space is the unit interval with the uniform law.  This law has
no atoms, so it is not the measure of any probability mass function and the
finite-observation epoch theorem does not apply to it.

Two losses are checked.

* The squared loss `(θ - z)^2` of a constant predictor `θ ∈ [0,1]`: the
  general epoch theorem bounds the crossing mass by `delta` for every horizon
  `N`, every endpoint `2 ≤ m ≤ N` and every predictor.
* The identity loss `z`: its variance under the uniform law is `1/12`, so the
  centering constant in the checked statement is a concrete positive number.

This is a process receipt for one loss function at a time.  It is not a
PAC-Bayes risk bound.
-/

namespace FormalSLT.Examples.CheckGeneralObservationVarianceReverseEpoch

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.GeneralObservationTransfer
open FormalSLT.PACBayes.GeneralObservationVarianceMGF
open FormalSLT.PACBayes.GeneralObservationVarianceReverse
open FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF

noncomputable section

/-! ### The observation law has no atoms -/

/-- Every single observation has probability zero under the uniform law. -/
theorem uniform_singleton_eq_zero (z : I) : (volume : Measure I) {z} = 0 := by
  rw [unitInterval.volume_apply]
  simp

/-! ### Squared loss of a constant predictor -/

/-- Squared loss of the constant predictor `θ` at the observation `z`. -/
def squaredLoss (θ z : I) : ℝ := ((θ : ℝ) - (z : ℝ)) ^ 2

theorem squaredLoss_measurable (θ : I) : Measurable (squaredLoss θ) := by
  unfold squaredLoss
  fun_prop

theorem squaredLoss_mem_Icc (θ z : I) :
    squaredLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  have hz := z.2
  refine ⟨sq_nonneg _, ?_⟩
  unfold squaredLoss
  nlinarith [hθ.1, hθ.2, hz.1, hz.2]

/-- For uniform observations on the unit interval and squared loss, the
sample-variance exponential with one endpoint-normalized coefficient crosses
`1 / delta` somewhere between prefix sizes `N` and `m` with probability at
most `delta`. -/
theorem uniform_squaredLoss_epoch_crossing_mass_le_delta
    (θ : I) (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {eta delta : ℝ} (heta : 0 ≤ eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN (squaredLoss θ)
              (variance (squaredLoss θ) volume) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta
                (variance (squaredLoss θ) volume)) k x)} ≤
      ENNReal.ofReal delta :=
  reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
    volume N m hN hm (squaredLoss_measurable θ) (squaredLoss_mem_Icc θ)
    heta hdelta

/-! ### Identity loss: an explicit centering constant -/

/-- The observation itself, read as a `[0,1]`-valued loss. -/
def identityLoss (z : I) : ℝ := (z : ℝ)

theorem identityLoss_measurable : Measurable identityLoss :=
  measurable_subtype_coe

theorem identityLoss_mem_Icc (z : I) :
    identityLoss z ∈ Set.Icc (0 : ℝ) 1 := z.2

/-- Integrals against the uniform law on the unit interval are interval
integrals over `[0,1]`. -/
theorem integral_uniform_eq_intervalIntegral (f : ℝ → ℝ) :
    (∫ z : I, f (z : ℝ) ∂volume) = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitInterval.measurePreserving_coe.integral_comp
      unitInterval.measurableEmbedding_coe f,
    intervalIntegral.integral_of_le zero_le_one]
  exact integral_Icc_eq_integral_Ioc

theorem identityLoss_mean_eq_half :
    (∫ z : I, identityLoss z ∂volume) = 1 / 2 := by
  have h := integral_uniform_eq_intervalIntegral (fun x ↦ x)
  simp only [identityLoss]
  rw [h, integral_id]
  norm_num

theorem identityLoss_secondMoment_eq_third :
    (∫ z : I, identityLoss z ^ 2 ∂volume) = 1 / 3 := by
  have h := integral_uniform_eq_intervalIntegral (fun x ↦ x ^ 2)
  simp only [identityLoss]
  rw [h, integral_pow]
  norm_num

/-- The variance of a uniform observation on the unit interval is `1/12`. -/
theorem identityLoss_variance_eq_twelfth :
    variance identityLoss (volume : Measure I) = 1 / 12 := by
  rw [variance_eq_secondMoment_sub_sq volume identityLoss_measurable
      identityLoss_mem_Icc,
    identityLoss_mean_eq_half, identityLoss_secondMoment_eq_third]
  norm_num

/-- The general sample-variance moment bound for uniform observations, with
its explicit centering constant `1/12`. -/
theorem uniform_identityLoss_normalizedLowerTailMGF_le_one
    {n : ℕ} (hn : 2 ≤ n) {eta : ℝ} (heta : 0 ≤ eta) :
    (∫ x : Fin n → I, Real.exp
        (eta * (n : ℝ) *
            (1 / 12 -
              FormalSLT.Statistics.ClassicalEstimation.sampleVarianceBessel
                (fun k ↦ identityLoss (x k))) -
          eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * (1 / 12) /
            (2 * ((n : ℝ) - 1)))
      ∂Measure.pi (fun _ : Fin n ↦ (volume : Measure I))) ≤ 1 := by
  have h := empiricalVariance_normalizedLowerTailMGF_le_one
    (volume : Measure I) hn identityLoss identityLoss_measurable
    identityLoss_mem_Icc heta
  rwa [identityLoss_variance_eq_twelfth] at h

/-! ### Every public theorem of the four modules, then this file -/

#check pushforwardMass_isPMF
#check pushforwardMass_toMeasure
#check integral_comp_eq_pushforwardSum
#check integral_pi_comp_eq_finiteProductSum
#check integral_mem_Icc_of_mem_Icc
#check sq_mem_Icc_of_mem_Icc
#check integral_pi_le_one_of_finiteAlphabet
#check continuous_sampleVarianceBessel
#check measurable_sampleVarianceBessel_comp
#check memLp_two_of_measurable_bounded
#check variance_eq_secondMoment_sub_sq
#check empiricalVariance_normalizedLowerTailMGF_le_one
#check empiricalVariance_lowerTailMGF_tolstikhinSeldin
#check continuous_sampleMean
#check jointMeanVarianceScore_expectation_le_one
#check measurable_prefixBesselVariance_ambient
#check measurable_prefixBesselVariance_of_measurable
#check prefixBesselVariance_mem_Icc_of_bounded
#check integrable_prefixBesselVariance_of_measurable_bounded
#check setIntegral_prefixBesselVariance_succ_eq_of_measurable_bounded
#check prefixBesselVariance_ae_eq_condExp_of_measurable_bounded
#check reverseBesselProcess_stronglyAdapted_of_measurable
#check reverseBesselProcess_integrable_of_measurable_bounded
#check reverseBesselProcess_mem_Icc_of_bounded
#check reverseBesselProcess_ae_eq_condExp_succ_of_measurable_bounded
#check reverseBesselProcess_martingale_of_measurable_bounded
#check reverseBesselAffineScore_martingale_of_measurable_bounded
#check reverseBesselAffineScore_le_of_bounded
#check reverseBesselExponentialProcess_integrable_of_measurable_bounded
#check reverseBesselExponentialProcess_submartingale_of_measurable_bounded
#check reverseBesselExponentialProcess_maximal_ineq_of_measurable_bounded
#check reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
#check reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
#check reverseBesselEpoch_maximal_le_one_of_measurable_bounded
#check reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
#check uniform_singleton_eq_zero
#check squaredLoss_measurable
#check squaredLoss_mem_Icc
#check uniform_squaredLoss_epoch_crossing_mass_le_delta
#check identityLoss_measurable
#check identityLoss_mem_Icc
#check integral_uniform_eq_intervalIntegral
#check identityLoss_mean_eq_half
#check identityLoss_secondMoment_eq_third
#check identityLoss_variance_eq_twelfth
#check uniform_identityLoss_normalizedLowerTailMGF_le_one

#print axioms pushforwardMass_isPMF
#print axioms pushforwardMass_toMeasure
#print axioms integral_comp_eq_pushforwardSum
#print axioms integral_pi_comp_eq_finiteProductSum
#print axioms integral_mem_Icc_of_mem_Icc
#print axioms sq_mem_Icc_of_mem_Icc
#print axioms integral_pi_le_one_of_finiteAlphabet
#print axioms continuous_sampleVarianceBessel
#print axioms measurable_sampleVarianceBessel_comp
#print axioms memLp_two_of_measurable_bounded
#print axioms variance_eq_secondMoment_sub_sq
#print axioms empiricalVariance_normalizedLowerTailMGF_le_one
#print axioms empiricalVariance_lowerTailMGF_tolstikhinSeldin
#print axioms continuous_sampleMean
#print axioms jointMeanVarianceScore_expectation_le_one
#print axioms measurable_prefixBesselVariance_ambient
#print axioms measurable_prefixBesselVariance_of_measurable
#print axioms prefixBesselVariance_mem_Icc_of_bounded
#print axioms integrable_prefixBesselVariance_of_measurable_bounded
#print axioms setIntegral_prefixBesselVariance_succ_eq_of_measurable_bounded
#print axioms prefixBesselVariance_ae_eq_condExp_of_measurable_bounded
#print axioms reverseBesselProcess_stronglyAdapted_of_measurable
#print axioms reverseBesselProcess_integrable_of_measurable_bounded
#print axioms reverseBesselProcess_mem_Icc_of_bounded
#print axioms reverseBesselProcess_ae_eq_condExp_succ_of_measurable_bounded
#print axioms reverseBesselProcess_martingale_of_measurable_bounded
#print axioms reverseBesselAffineScore_martingale_of_measurable_bounded
#print axioms reverseBesselAffineScore_le_of_bounded
#print axioms reverseBesselExponentialProcess_integrable_of_measurable_bounded
#print axioms reverseBesselExponentialProcess_submartingale_of_measurable_bounded
#print axioms reverseBesselExponentialProcess_maximal_ineq_of_measurable_bounded
#print axioms reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
#print axioms reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
#print axioms reverseBesselEpoch_maximal_le_one_of_measurable_bounded
#print axioms reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
#print axioms uniform_singleton_eq_zero
#print axioms squaredLoss_measurable
#print axioms squaredLoss_mem_Icc
#print axioms uniform_squaredLoss_epoch_crossing_mass_le_delta
#print axioms identityLoss_measurable
#print axioms identityLoss_mem_Icc
#print axioms integral_uniform_eq_intervalIntegral
#print axioms identityLoss_mean_eq_half
#print axioms identityLoss_secondMoment_eq_third
#print axioms identityLoss_variance_eq_twelfth
#print axioms uniform_identityLoss_normalizedLowerTailMGF_le_one

end

end FormalSLT.Examples.CheckGeneralObservationVarianceReverseEpoch
