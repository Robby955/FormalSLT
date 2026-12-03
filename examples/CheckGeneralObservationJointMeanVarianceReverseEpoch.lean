import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverseEpoch
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for the general-law joint mean and variance reverse epoch

The observation space is the unit interval with the uniform law, and the loss
is the squared loss `(θ - z)^2` of a constant predictor `θ ∈ [0,1]`.

For every horizon `N`, endpoint `2 ≤ m ≤ N`, tilt `t ≥ 0` and admissible
variance coefficient `eta`, the joint mean and Bessel-variance exponential
reaches `1 / delta` somewhere between prefix sizes `N` and `m` with probability
at most `delta`.  The second statement fixes `t = 1` and `eta = 1/2`, a pair
that is admissible for every endpoint, so the hypothesis on the coefficient is
not vacuous.

This is a process receipt for one predictor at a time.  It is not a PAC-Bayes
risk bound.
-/

namespace FormalSLT.Examples.CheckGeneralObservationJointMeanVarianceReverseEpoch

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverse

noncomputable section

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

/-- Joint epoch crossing bound for uniform observations and squared loss. -/
theorem uniform_squaredLoss_joint_epoch_crossing_mass_le_delta
    (θ : I) (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {t eta delta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVarianceExponentialProcess
              N hN m volume (squaredLoss θ) t eta k x)} ≤
      ENNReal.ofReal delta :=
  reverseJointMeanVarianceEpoch_crossing_mass_le_delta_of_measurable_bounded
    volume N m hN hm (squaredLoss_measurable θ) (squaredLoss_mem_Icc θ)
    ht heta hkappa hdelta

/-- The coefficient `eta = 1/2` is admissible at every endpoint `m ≥ 2`. -/
theorem kappa_half_nonneg {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ finiteJointMeanVarianceKappa m (1 / 2) := by
  refine finiteJointMeanVarianceKappa_nonneg_of_eta_mul_card_le hm
    (by norm_num) ?_
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  linarith

/-- The joint epoch crossing bound at the explicit pair `t = 1`,
`eta = 1/2`. -/
theorem uniform_squaredLoss_joint_epoch_crossing_mass_le_delta_explicit
    (θ : I) (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVarianceExponentialProcess
              N hN m volume (squaredLoss θ) 1 (1 / 2) k x)} ≤
      ENNReal.ofReal delta :=
  uniform_squaredLoss_joint_epoch_crossing_mass_le_delta θ N m hN hm
    (by norm_num) (by norm_num) (kappa_half_nonneg hm.1) hdelta

/-! ### Every public theorem of the module, then this file -/

#check measure_inv_le_le_ofReal_of_forall_mul_le_one
#check measurable_sampleMean_comp
#check measurable_prefixSampleMean_ambient
#check measurable_prefixSampleMean_of_measurable
#check prefixSampleMean_mem_Icc_of_bounded
#check integrable_prefixSampleMean_of_measurable_bounded
#check setIntegral_prefixSampleMean_succ_eq_of_measurable_bounded
#check prefixSampleMean_ae_eq_condExp_of_measurable_bounded
#check reverseMeanProcess_stronglyAdapted_of_measurable
#check reverseMeanProcess_integrable_of_measurable_bounded
#check reverseMeanProcess_ae_eq_condExp_succ_of_measurable_bounded
#check reverseMeanProcess_martingale_of_measurable_bounded
#check reverseJointMeanVarianceScore_samplePermutation
#check reverseJointMeanVarianceExponentialProcess_samplePermutation
#check reverseJointMeanVarianceScore_martingale_of_measurable_bounded
#check reverseJointMeanVarianceScore_le_of_bounded
#check reverseJointMeanVarianceExponentialProcess_integrable_of_measurable_bounded
#check reverseJointMeanVarianceExponentialProcess_submartingale_of_measurable_bounded
#check reverseJointMeanVarianceExponentialProcess_nonneg
#check reverseJointMeanVarianceScore_endpoint
#check reverseJointMeanVarianceEpoch_endpoint_integral_le_one_of_measurable_bounded
#check reverseJointMeanVarianceExponentialProcess_maximal_ineq_of_measurable_bounded
#check reverseJointMeanVarianceEpoch_maximal_le_one_of_measurable_bounded
#check reverseJointMeanVarianceEpoch_crossing_mass_le_delta_of_measurable_bounded
#check squaredLoss_measurable
#check squaredLoss_mem_Icc
#check uniform_squaredLoss_joint_epoch_crossing_mass_le_delta
#check kappa_half_nonneg
#check uniform_squaredLoss_joint_epoch_crossing_mass_le_delta_explicit

#print axioms measure_inv_le_le_ofReal_of_forall_mul_le_one
#print axioms measurable_sampleMean_comp
#print axioms measurable_prefixSampleMean_ambient
#print axioms measurable_prefixSampleMean_of_measurable
#print axioms prefixSampleMean_mem_Icc_of_bounded
#print axioms integrable_prefixSampleMean_of_measurable_bounded
#print axioms setIntegral_prefixSampleMean_succ_eq_of_measurable_bounded
#print axioms prefixSampleMean_ae_eq_condExp_of_measurable_bounded
#print axioms reverseMeanProcess_stronglyAdapted_of_measurable
#print axioms reverseMeanProcess_integrable_of_measurable_bounded
#print axioms reverseMeanProcess_ae_eq_condExp_succ_of_measurable_bounded
#print axioms reverseMeanProcess_martingale_of_measurable_bounded
#print axioms reverseJointMeanVarianceScore_samplePermutation
#print axioms reverseJointMeanVarianceExponentialProcess_samplePermutation
#print axioms reverseJointMeanVarianceScore_martingale_of_measurable_bounded
#print axioms reverseJointMeanVarianceScore_le_of_bounded
#print axioms reverseJointMeanVarianceExponentialProcess_integrable_of_measurable_bounded
#print axioms reverseJointMeanVarianceExponentialProcess_submartingale_of_measurable_bounded
#print axioms reverseJointMeanVarianceExponentialProcess_nonneg
#print axioms reverseJointMeanVarianceScore_endpoint
#print axioms reverseJointMeanVarianceEpoch_endpoint_integral_le_one_of_measurable_bounded
#print axioms reverseJointMeanVarianceExponentialProcess_maximal_ineq_of_measurable_bounded
#print axioms reverseJointMeanVarianceEpoch_maximal_le_one_of_measurable_bounded
#print axioms reverseJointMeanVarianceEpoch_crossing_mass_le_delta_of_measurable_bounded
#print axioms squaredLoss_measurable
#print axioms squaredLoss_mem_Icc
#print axioms uniform_squaredLoss_joint_epoch_crossing_mass_le_delta
#print axioms kappa_half_nonneg
#print axioms uniform_squaredLoss_joint_epoch_crossing_mass_le_delta_explicit

end

end FormalSLT.Examples.CheckGeneralObservationJointMeanVarianceReverseEpoch
