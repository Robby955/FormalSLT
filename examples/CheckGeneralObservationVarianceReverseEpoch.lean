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
  general epoch theorem bounds the crossing mass by `delta` for every horizon,
  every endpoint and every predictor.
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

#check integral_pi_le_one_of_finiteAlphabet
#check empiricalVariance_normalizedLowerTailMGF_le_one
#check empiricalVariance_lowerTailMGF_tolstikhinSeldin
#check jointMeanVarianceScore_expectation_le_one
#check reverseBesselProcess_martingale_of_measurable_bounded
#check reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
#check reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
#check reverseBesselEpoch_maximal_le_one_of_measurable_bounded
#check reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
#check uniform_singleton_eq_zero
#check uniform_squaredLoss_epoch_crossing_mass_le_delta
#check identityLoss_variance_eq_twelfth
#check uniform_identityLoss_normalizedLowerTailMGF_le_one

#print axioms integral_pi_le_one_of_finiteAlphabet
#print axioms empiricalVariance_normalizedLowerTailMGF_le_one
#print axioms empiricalVariance_lowerTailMGF_tolstikhinSeldin
#print axioms jointMeanVarianceScore_expectation_le_one
#print axioms reverseBesselProcess_martingale_of_measurable_bounded
#print axioms reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
#print axioms reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
#print axioms reverseBesselEpoch_maximal_le_one_of_measurable_bounded
#print axioms reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
#print axioms uniform_singleton_eq_zero
#print axioms uniform_squaredLoss_epoch_crossing_mass_le_delta
#print axioms identityLoss_variance_eq_twelfth
#print axioms uniform_identityLoss_normalizedLowerTailMGF_le_one

end

end FormalSLT.Examples.CheckGeneralObservationVarianceReverseEpoch
