import FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for the square-root reverse-epoch bound under a general observation law

Observations are uniform on the unit interval.  The hypothesis space is also
the unit interval: the predictor `θ` always predicts the constant `θ`, and its
loss at the observation `z` is the squared loss `(θ - z)^2`.  The prior is any
probability measure on predictors.  Neither space is finite or countable.

Three statements are checked for one reverse epoch with horizon `N` and
endpoint `2 ≤ m ≤ N`.

* The crossing event is measurable.
* It has mass at most `delta`.
* Off it, every prefix size `s` with `m ≤ s ≤ N` and every posterior that is
  absolutely continuous with respect to the prior and has an integrable
  log-likelihood ratio satisfy the square-root bound.  No tilt appears in the
  statement.

The bound covers one epoch with a finite horizon.  It is not uniform over all
sample sizes.
-/

namespace FormalSLT.Examples.CheckGeneralObservationEmpiricalBernsteinReverseSqrt

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.FiniteEmpiricalBernsteinSqrt
open FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt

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

/-- The crossing event of one epoch is measurable. -/
theorem uniform_squaredLoss_sqrtFailure_measurableSet
    (prior : Measure I) [IsProbabilityMeasure prior]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (delta : ℝ) :
    MeasurableSet
      (empiricalBernsteinReverseSqrtFailure
        N hN m (volume : Measure I) prior squaredLoss delta) :=
  measurableSet_empiricalBernsteinReverseSqrtFailure
    N hN m volume prior squaredLoss_measurable_uncurry squaredLoss_mem_Icc
    delta

/-- The crossing event of one epoch has mass at most `delta`. -/
theorem uniform_squaredLoss_sqrtFailure_mass_le_delta
    (prior : Measure I) [IsProbabilityMeasure prior]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ (volume : Measure I))
        (empiricalBernsteinReverseSqrtFailure
          N hN m (volume : Measure I) prior squaredLoss delta) ≤
      ENNReal.ofReal delta :=
  empiricalBernsteinReverseSqrtFailure_mass_le_delta
    N m hN hm volume prior squaredLoss_measurable_uncurry squaredLoss_mem_Icc
    hdelta

/-- Off the crossing event, every posterior on predictors that is absolutely
continuous with respect to the prior and has an integrable log-likelihood
ratio satisfies the square-root bound at every prefix size in the epoch. -/
theorem uniform_squaredLoss_posteriorRisk_prefix_lt_sqrt
    (prior posterior : Measure I)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposterior : posterior ≪ prior)
    (N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : Fin N → I)
    (hx : x ∉ empiricalBernsteinReverseSqrtFailure
      N hN m (volume : Measure I) prior squaredLoss delta)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, squaredLoss θ z ∂(volume : Measure I)) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (squaredLoss θ) x ∂posterior) +
        (5 / 4 : ℝ) * Real.sqrt
          (2 * (∫ θ, prefixBesselVariance hsN (squaredLoss θ) x ∂posterior) *
            ((InformationTheory.klDiv posterior prior).toReal +
              Real.log
                ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) /
                  delta)) / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ((InformationTheory.klDiv posterior prior).toReal +
            Real.log
              ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) /
                delta)) / (m : ℝ) :=
  empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem
    N m s hN hm hms hsN volume prior posterior hposterior
    squaredLoss_measurable_uncurry squaredLoss_mem_Icc hdelta hdelta_one
    x hx hllr

/-! ### Every public theorem of the module, then this file -/

#check lt_sqrt_form_of_dyadic_atoms
#check measurable_reverseJointMeanVariancePriorMixture
#check measurableSet_reverseJointMeanVarianceBadPaths
#check measurableSet_reverseJointMeanVarianceCatalogBadPaths
#check reverseJointMeanVarianceCatalogBadPaths_mass_le_delta
#check reverseJointMeanVarianceCatalog_posteriorRisk_prefix_lt_of_not_mem
#check measurableSet_empiricalBernsteinReverseDyadicFailure
#check empiricalBernsteinReverseDyadicFailure_mass_le_delta
#check integral_prefixBesselVariance_mem_Icc
#check empiricalBernsteinReverseDyadic_posteriorRisk_prefix_lt_sqrt_of_not_mem
#check measurableSet_empiricalBernsteinReverseSqrtFailure
#check empiricalBernsteinReverseSqrtFailure_mass_le_delta
#check empiricalBernsteinReverseGridDepth_coverage
#check empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem
#check squaredLoss_measurable_uncurry
#check squaredLoss_mem_Icc
#check uniform_squaredLoss_sqrtFailure_measurableSet
#check uniform_squaredLoss_sqrtFailure_mass_le_delta
#check uniform_squaredLoss_posteriorRisk_prefix_lt_sqrt

#print axioms lt_sqrt_form_of_dyadic_atoms
#print axioms measurable_reverseJointMeanVariancePriorMixture
#print axioms measurableSet_reverseJointMeanVarianceBadPaths
#print axioms measurableSet_reverseJointMeanVarianceCatalogBadPaths
#print axioms reverseJointMeanVarianceCatalogBadPaths_mass_le_delta
#print axioms reverseJointMeanVarianceCatalog_posteriorRisk_prefix_lt_of_not_mem
#print axioms measurableSet_empiricalBernsteinReverseDyadicFailure
#print axioms empiricalBernsteinReverseDyadicFailure_mass_le_delta
#print axioms integral_prefixBesselVariance_mem_Icc
#print axioms empiricalBernsteinReverseDyadic_posteriorRisk_prefix_lt_sqrt_of_not_mem
#print axioms measurableSet_empiricalBernsteinReverseSqrtFailure
#print axioms empiricalBernsteinReverseSqrtFailure_mass_le_delta
#print axioms empiricalBernsteinReverseGridDepth_coverage
#print axioms empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms uniform_squaredLoss_sqrtFailure_measurableSet
#print axioms uniform_squaredLoss_sqrtFailure_mass_le_delta
#print axioms uniform_squaredLoss_posteriorRisk_prefix_lt_sqrt

end

end FormalSLT.Examples.CheckGeneralObservationEmpiricalBernsteinReverseSqrt
