import FormalSLT.PACBayes.GeneralObservationReversePACBayes
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for reverse-epoch PAC-Bayes under a general observation law

Observations are uniform on the unit interval.  The hypothesis space is also
the unit interval: the predictor `θ` always predicts the constant `θ`, and its
loss at the observation `z` is the squared loss `(θ - z)^2`.  The prior is the
uniform law on predictors.  Neither space is finite or countable.

Two statements are checked for one reverse epoch with horizon `N` and endpoint
`2 ≤ m ≤ N`.

* The crossing event has mass at most `delta`.
* Off that event, every prefix size `s` with `m ≤ s ≤ N` and every posterior
  that is absolutely continuous with respect to the uniform prior and has an
  integrable log-likelihood ratio satisfy the risk bound with the
  posterior-averaged prefix mean, the posterior-averaged Bessel variance and
  one Kullback-Leibler term.

The tilt and the variance coefficient are fixed.  This is not a bound that is
uniform over all sample sizes.  The last two statements instantiate the pair
`t = 1/4`, `eta = 1/2` at the endpoint `m = 2`, which satisfies the balance
condition, so the hypotheses of the risk bound can be met.
-/

namespace FormalSLT.Examples.CheckGeneralObservationReversePACBayes

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.GeneralObservationReversePACBayes

noncomputable section

/-- Squared loss of the constant predictor `θ` at the observation `z`. -/
def squaredLoss (θ z : I) : ℝ := ((θ : ℝ) - (z : ℝ)) ^ 2

theorem squaredLoss_measurable_uncurry :
    Measurable (Function.uncurry squaredLoss) := by
  unfold Function.uncurry squaredLoss
  fun_prop

theorem squaredLoss_mem_Icc (θ z : I) :
    squaredLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  have hz := z.2
  refine ⟨sq_nonneg _, ?_⟩
  unfold squaredLoss
  nlinarith [hθ.1, hθ.2, hz.1, hz.2]

/-- The crossing event of one epoch has mass at most `delta` for uniform
observations, a uniform prior on predictors and squared loss. -/
theorem uniform_squaredLoss_badPaths_mass_le_delta
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {t eta delta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        (reverseJointMeanVarianceBadPaths (volume : Measure I)
          N hN m (volume : Measure I) squaredLoss t eta delta) ≤
      ENNReal.ofReal delta :=
  reverseJointMeanVarianceBadPaths_mass_le_delta
    volume volume N m hN hm squaredLoss_measurable_uncurry squaredLoss_mem_Icc
    ht heta hkappa hdelta

/-- Off the crossing event, every posterior on predictors that is absolutely
continuous with respect to the uniform prior and has an integrable
log-likelihood ratio satisfies the single-epoch risk bound at every prefix
size in the epoch. -/
theorem uniform_squaredLoss_posteriorRisk_prefix_lt
    (posterior : Measure I) [IsProbabilityMeasure posterior]
    (hposterior : posterior ≪ (volume : Measure I))
    (N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    {t eta delta : ℝ} (ht : 0 < t)
    (hbalance :
      (m : ℝ) * (Real.exp t - 1 - t) ≤
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta)
    (hdelta : 0 < delta) (x : Fin N → I)
    (hx : x ∉ reverseJointMeanVarianceBadPaths (volume : Measure I)
      N hN m (volume : Measure I) squaredLoss t eta delta)
    (hllr : Integrable (llr posterior (volume : Measure I)) posterior) :
    (∫ θ, (∫ z, squaredLoss θ z ∂(volume : Measure I)) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (squaredLoss θ) x ∂posterior) +
        ((InformationTheory.klDiv posterior (volume : Measure I)).toReal +
          Real.log (1 / delta)) / (t * (m : ℝ)) +
        (eta / t) *
          (∫ θ, prefixBesselVariance hsN (squaredLoss θ) x ∂posterior) :=
  reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem
    volume posterior hposterior volume N m s hN hm hms hsN
    squaredLoss_measurable_uncurry squaredLoss_mem_Icc ht hbalance hdelta
    x hx hllr

/-! ### An explicit admissible tilt -/

/-- The variance coefficient at the endpoint `m = 2` and `eta = 1/2`. -/
theorem kappa_two_half : finiteJointMeanVarianceKappa 2 (1 / 2) = 1 / 2 := by
  unfold finiteJointMeanVarianceKappa
  norm_num

/-- The pair `t = 1/4`, `eta = 1/2` satisfies the balance condition at the
endpoint `m = 2`, so the hypotheses of the risk bound can be met. -/
theorem balance_two_quarter_half :
    ((2 : ℕ) : ℝ) * (Real.exp (1 / 4) - 1 - 1 / 4) ≤
      Real.exp (-(1 / 4)) * finiteJointMeanVarianceKappa 2 (1 / 2) := by
  have hlow : (3 : ℝ) / 4 ≤ Real.exp (-(1 / 4)) := by
    have h := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hmul : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    simp
  have hprod := mul_nonneg (Real.exp_pos (1 / 4 : ℝ)).le (sub_nonneg.mpr hlow)
  have hup : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    nlinarith [hprod, hmul]
  rw [kappa_two_half]
  push_cast
  linarith

/-- The crossing bound at the explicit pair `t = 1/4`, `eta = 1/2` and the
endpoint `m = 2`. -/
theorem uniform_squaredLoss_badPaths_mass_le_delta_explicit
    (N : ℕ) (hN : 2 ≤ N) {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        (reverseJointMeanVarianceBadPaths (volume : Measure I)
          N hN 2 (volume : Measure I) squaredLoss (1 / 4) (1 / 2) delta) ≤
      ENNReal.ofReal delta :=
  uniform_squaredLoss_badPaths_mass_le_delta N 2 hN ⟨le_rfl, hN⟩
    (by norm_num) (by norm_num) (by rw [kappa_two_half]; norm_num) hdelta

/-- The risk bound at the explicit pair `t = 1/4`, `eta = 1/2` and the endpoint
`m = 2`, for every prefix size `2 ≤ s ≤ N`. -/
theorem uniform_squaredLoss_posteriorRisk_prefix_lt_explicit
    (posterior : Measure I) [IsProbabilityMeasure posterior]
    (hposterior : posterior ≪ (volume : Measure I))
    (N s : ℕ) (hN : 2 ≤ N) (hs : 2 ≤ s) (hsN : s ≤ N)
    {delta : ℝ} (hdelta : 0 < delta) (x : Fin N → I)
    (hx : x ∉ reverseJointMeanVarianceBadPaths (volume : Measure I)
      N hN 2 (volume : Measure I) squaredLoss (1 / 4) (1 / 2) delta)
    (hllr : Integrable (llr posterior (volume : Measure I)) posterior) :
    (∫ θ, (∫ z, squaredLoss θ z ∂(volume : Measure I)) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (squaredLoss θ) x ∂posterior) +
        ((InformationTheory.klDiv posterior (volume : Measure I)).toReal +
          Real.log (1 / delta)) / (1 / 4 * ((2 : ℕ) : ℝ)) +
        (1 / 2 / (1 / 4)) *
          (∫ θ, prefixBesselVariance hsN (squaredLoss θ) x ∂posterior) :=
  uniform_squaredLoss_posteriorRisk_prefix_lt posterior hposterior
    N 2 s hN le_rfl hs hsN (by norm_num) balance_two_quarter_half hdelta
    x hx hllr

/-! ### Every public theorem of the module, then this file -/

#check measurable_section_of_uncurry
#check measurable_populationRisk
#check measurable_populationVariance
#check variance_mem_Icc_of_measurable_bounded
#check measurable_prefixSampleMean_uncurry
#check measurable_prefixBesselVariance_uncurry
#check measurable_reverseJointMeanVarianceScore_uncurry
#check abs_reverseJointMeanVarianceScore_le
#check reverseJointMeanVarianceScore_integrable_parameter
#check reverseJointMeanVarianceExponential_integrable_parameter
#check reverseJointMeanVarianceExponentialProcess_integrable_prod
#check reverseJointMeanVariancePriorMixture_nonneg
#check measurable_prefixExchangeable_integral_of_invariant_of_measurable
#check reverseJointMeanVariancePriorMixture_stronglyAdapted
#check reverseJointMeanVariancePriorMixture_submartingale
#check reverseJointMeanVariancePriorMixture_endpoint_integral_le_one
#check reverseJointMeanVariancePriorMixture_maximal_le_one
#check reverseJointMeanVarianceBadPaths_mass_le_delta
#check reverseJointMeanVariance_posteriorScore_lt_of_not_mem
#check measurable_prefixSampleMean_parameter
#check measurable_prefixBesselVariance_parameter
#check integrable_populationRisk_parameter
#check integrable_prefixSampleMean_parameter
#check integrable_prefixBesselVariance_parameter
#check reverseJointMeanVarianceScore_sub_eq_prefix
#check empiricalPart_le_reverseJointMeanVarianceScore
#check lt_add_div_add_of_scaled_gap_lt
#check reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem
#check squaredLoss_measurable_uncurry
#check squaredLoss_mem_Icc
#check uniform_squaredLoss_badPaths_mass_le_delta
#check uniform_squaredLoss_posteriorRisk_prefix_lt
#check kappa_two_half
#check balance_two_quarter_half
#check uniform_squaredLoss_badPaths_mass_le_delta_explicit
#check uniform_squaredLoss_posteriorRisk_prefix_lt_explicit

#print axioms measurable_section_of_uncurry
#print axioms measurable_populationRisk
#print axioms measurable_populationVariance
#print axioms variance_mem_Icc_of_measurable_bounded
#print axioms measurable_prefixSampleMean_uncurry
#print axioms measurable_prefixBesselVariance_uncurry
#print axioms measurable_reverseJointMeanVarianceScore_uncurry
#print axioms abs_reverseJointMeanVarianceScore_le
#print axioms reverseJointMeanVarianceScore_integrable_parameter
#print axioms reverseJointMeanVarianceExponential_integrable_parameter
#print axioms reverseJointMeanVarianceExponentialProcess_integrable_prod
#print axioms reverseJointMeanVariancePriorMixture_nonneg
#print axioms measurable_prefixExchangeable_integral_of_invariant_of_measurable
#print axioms reverseJointMeanVariancePriorMixture_stronglyAdapted
#print axioms reverseJointMeanVariancePriorMixture_submartingale
#print axioms reverseJointMeanVariancePriorMixture_endpoint_integral_le_one
#print axioms reverseJointMeanVariancePriorMixture_maximal_le_one
#print axioms reverseJointMeanVarianceBadPaths_mass_le_delta
#print axioms reverseJointMeanVariance_posteriorScore_lt_of_not_mem
#print axioms measurable_prefixSampleMean_parameter
#print axioms measurable_prefixBesselVariance_parameter
#print axioms integrable_populationRisk_parameter
#print axioms integrable_prefixSampleMean_parameter
#print axioms integrable_prefixBesselVariance_parameter
#print axioms reverseJointMeanVarianceScore_sub_eq_prefix
#print axioms empiricalPart_le_reverseJointMeanVarianceScore
#print axioms lt_add_div_add_of_scaled_gap_lt
#print axioms reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms uniform_squaredLoss_badPaths_mass_le_delta
#print axioms uniform_squaredLoss_posteriorRisk_prefix_lt
#print axioms kappa_two_half
#print axioms balance_two_quarter_half
#print axioms uniform_squaredLoss_badPaths_mass_le_delta_explicit
#print axioms uniform_squaredLoss_posteriorRisk_prefix_lt_explicit

end

end FormalSLT.Examples.CheckGeneralObservationReversePACBayes
