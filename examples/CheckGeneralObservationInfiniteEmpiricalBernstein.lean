import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for the all-sample-size bound under a general observation law

Two instances of `exists_generalInfiniteEmpiricalBernstein_event` with squared
loss and real-valued observations.

* **Uniform observations.**  Observations are uniform on the unit interval,
  the predictor `θ ∈ [0,1]` always predicts `θ`, and the loss is `(θ - z)^2`.
  The prior on predictors is any probability measure.
* **Regression with a covariate.**  An observation is a pair `(x, y)` in the
  unit square with an arbitrary joint law.  The predictor with slope
  `θ ∈ [0,1]` predicts `θ * x`, and the loss is `(θ * x - y)^2`.

In each instance one measurable set of infinite iid paths has mass at most
`delta`, and off it the empirical-Bernstein PAC-Bayes bound holds for every
sample size `n ≥ 2` and every posterior that is absolutely continuous with
respect to the prior and has an integrable log-likelihood ratio.

The last statements check that the hypotheses can be met: some path lies off
the exceptional set, and the prior itself is an admissible posterior with a
zero Kullback-Leibler term.

The loss is bounded in `[0,1]` in both instances.  The predictors are a
one-parameter family, not a general regression class.
-/

namespace FormalSLT.Examples.CheckGeneralObservationInfiniteEmpiricalBernstein

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

noncomputable section

/-! ### Uniform observations and constant predictors -/

theorem squaredLoss_measurable_uncurry :
    Measurable (Function.uncurry
      (fun (θ z : I) ↦ ((θ : ℝ) - (z : ℝ)) ^ 2)) := by
  unfold Function.uncurry
  fun_prop

theorem squaredLoss_mem_Icc (θ z : I) :
    ((θ : ℝ) - (z : ℝ)) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  have hz := z.2
  exact ⟨sq_nonneg _, by nlinarith [hθ.1, hθ.2, hz.1, hz.2]⟩

/-- All-sample-size empirical-Bernstein PAC-Bayes bound for squared loss with
uniform observations on the unit interval and an arbitrary prior. -/
theorem uniform_squaredLoss_allSampleSizes
    (prior : Measure I) [IsProbabilityMeasure prior]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I)) E ≤
        ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ posterior : Measure I, IsProbabilityMeasure posterior →
          posterior ≪ prior →
          Integrable (llr posterior prior) posterior →
          (∫ θ : I, (∫ z : I, ((θ : ℝ) - (z : ℝ)) ^ 2 ∂volume) ∂posterior) <
            (∫ θ : I, sampleMean
                (fun k : Fin n ↦
                  ((θ : ℝ) - ((natSamplePrefix n x k : I) : ℝ)) ^ 2)
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                ((∫ θ : I, sampleVarianceBessel
                    (fun k : Fin n ↦
                      ((θ : ℝ) - ((natSamplePrefix n x k : I) : ℝ)) ^ 2)
                  ∂posterior) *
                  continuousInfiniteEmpiricalBernsteinComplexity
                    n delta prior posterior / (n : ℝ)) +
              5 * continuousInfiniteEmpiricalBernsteinComplexity
                n delta prior posterior / (n : ℝ) :=
  exists_generalInfiniteEmpiricalBernstein_event
    (volume : Measure I) prior squaredLoss_measurable_uncurry
    squaredLoss_mem_Icc hdelta hdelta_one

/-! ### Regression with a covariate under an arbitrary joint law -/

/-- Squared loss of the slope `θ` at the observation `(x, y)`. -/
def slopeLoss (θ : I) (z : I × I) : ℝ :=
  ((θ : ℝ) * (z.1 : ℝ) - (z.2 : ℝ)) ^ 2

theorem slopeLoss_measurable_uncurry :
    Measurable (Function.uncurry slopeLoss) := by
  unfold Function.uncurry slopeLoss
  fun_prop

theorem slopeLoss_mem_Icc (θ : I) (z : I × I) :
    slopeLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  have hx := z.1.2
  have hy := z.2.2
  have ha0 : 0 ≤ (θ : ℝ) * (z.1 : ℝ) := mul_nonneg hθ.1 hx.1
  have ha1 : (θ : ℝ) * (z.1 : ℝ) ≤ 1 := mul_le_one₀ hθ.2 hx.1 hx.2
  refine ⟨sq_nonneg _, ?_⟩
  unfold slopeLoss
  nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1),
    mul_nonneg hy.1 (sub_nonneg.2 hy.2),
    mul_nonneg (sub_nonneg.2 ha1) (sub_nonneg.2 hy.2), mul_nonneg ha0 hy.1]

/-- All-sample-size empirical-Bernstein PAC-Bayes bound for squared-loss
regression through the origin, for an arbitrary joint law of the covariate and
the response on the unit square and an arbitrary prior on the slope. -/
theorem slope_regression_allSampleSizes
    (mu : Measure (I × I)) [IsProbabilityMeasure mu]
    (prior : Measure I) [IsProbabilityMeasure prior]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → I × I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ posterior : Measure I, IsProbabilityMeasure posterior →
          posterior ≪ prior →
          Integrable (llr posterior prior) posterior →
          (∫ θ, (∫ z, slopeLoss θ z ∂mu) ∂posterior) <
            (∫ θ, sampleMean
                (fun k : Fin n ↦ slopeLoss θ (natSamplePrefix n x k))
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                ((∫ θ, sampleVarianceBessel
                    (fun k : Fin n ↦ slopeLoss θ (natSamplePrefix n x k))
                  ∂posterior) *
                  continuousInfiniteEmpiricalBernsteinComplexity
                    n delta prior posterior / (n : ℝ)) +
              5 * continuousInfiniteEmpiricalBernsteinComplexity
                n delta prior posterior / (n : ℝ) :=
  exists_generalInfiniteEmpiricalBernstein_event
    mu prior slopeLoss_measurable_uncurry slopeLoss_mem_Icc hdelta hdelta_one

/-! ### The hypotheses can be met -/

/-- Some infinite path lies off the exceptional set of the regression
instance. -/
theorem slope_regression_good_path_exists
    (mu : Measure (I × I)) [IsProbabilityMeasure mu]
    (prior : Measure I) [IsProbabilityMeasure prior]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ x : ℕ → I × I,
      x ∉ generalInfiniteEmpiricalBernsteinFailure mu prior slopeLoss delta :=
  generalInfiniteEmpiricalBernsteinFailure_compl_nonempty
    mu prior slopeLoss_measurable_uncurry slopeLoss_mem_Icc hdelta hdelta_one

/-- The prior is an admissible posterior: its log-likelihood ratio against
itself is integrable. -/
theorem integrable_llr_self (prior : Measure I) [IsProbabilityMeasure prior] :
    Integrable (llr prior prior) prior :=
  (integrable_congr (llr_self prior)).mpr (integrable_zero _ _ _)

/-- With the prior as posterior the Kullback-Leibler term vanishes, and the
bound holds off the exceptional set at every sample size `n ≥ 2`. -/
theorem slope_regression_prior_bound
    (mu : Measure (I × I)) [IsProbabilityMeasure mu]
    (prior : Measure I) [IsProbabilityMeasure prior]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : ℕ → I × I)
    (hx : x ∉ generalInfiniteEmpiricalBernsteinFailure
      mu prior slopeLoss delta)
    (n : ℕ) (hn : 2 ≤ n) :
    (∫ θ, (∫ z, slopeLoss θ z ∂mu) ∂prior) <
      (∫ θ, sampleMean (fun k : Fin n ↦ slopeLoss θ (natSamplePrefix n x k))
        ∂prior) +
        (5 / 2 : ℝ) * Real.sqrt
          ((∫ θ, sampleVarianceBessel
              (fun k : Fin n ↦ slopeLoss θ (natSamplePrefix n x k)) ∂prior) *
            Real.log
              ((((Nat.log 2 n : ℕ) : ℝ) *
                (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta) /
            (n : ℝ)) +
        5 * Real.log
            ((((Nat.log 2 n : ℕ) : ℝ) *
              (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta) /
          (n : ℝ) := by
  have h := generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem
    mu prior prior Measure.AbsolutelyContinuous.rfl
    slopeLoss_measurable_uncurry slopeLoss_mem_Icc hdelta hdelta_one
    x hx n hn (integrable_llr_self prior)
  have hcomplexity :
      continuousInfiniteEmpiricalBernsteinComplexity n delta prior prior =
        Real.log
          ((((Nat.log 2 n : ℕ) : ℝ) *
            (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta) := by
    unfold continuousInfiniteEmpiricalBernsteinComplexity
    rw [InformationTheory.klDiv_self]
    simp
  rw [hcomplexity] at h
  exact h

/-! ### Every public theorem of the module, then this file -/

#check lt_sampleSize_form_of_floor_form
#check prefixSampleMean_natSamplePrefix
#check prefixBesselVariance_natSamplePrefix
#check measurableSet_generalInfiniteEmpiricalBernsteinFailure
#check generalInfiniteEmpiricalBernsteinFailure_mass_le_delta
#check generalInfiniteEmpiricalBernsteinFailure_compl_nonempty
#check generalInfiniteEmpiricalBernstein_posteriorRisk_lt_of_not_mem
#check integral_sampleVarianceBessel_natSamplePrefix_nonneg
#check generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem
#check exists_generalInfiniteEmpiricalBernstein_event
#check squaredLoss_measurable_uncurry
#check squaredLoss_mem_Icc
#check uniform_squaredLoss_allSampleSizes
#check slopeLoss_measurable_uncurry
#check slopeLoss_mem_Icc
#check slope_regression_allSampleSizes
#check slope_regression_good_path_exists
#check integrable_llr_self
#check slope_regression_prior_bound

#print axioms lt_sampleSize_form_of_floor_form
#print axioms prefixSampleMean_natSamplePrefix
#print axioms prefixBesselVariance_natSamplePrefix
#print axioms measurableSet_generalInfiniteEmpiricalBernsteinFailure
#print axioms generalInfiniteEmpiricalBernsteinFailure_mass_le_delta
#print axioms generalInfiniteEmpiricalBernsteinFailure_compl_nonempty
#print axioms generalInfiniteEmpiricalBernstein_posteriorRisk_lt_of_not_mem
#print axioms integral_sampleVarianceBessel_natSamplePrefix_nonneg
#print axioms generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem
#print axioms exists_generalInfiniteEmpiricalBernstein_event
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms uniform_squaredLoss_allSampleSizes
#print axioms slopeLoss_measurable_uncurry
#print axioms slopeLoss_mem_Icc
#print axioms slope_regression_allSampleSizes
#print axioms slope_regression_good_path_exists
#print axioms integrable_llr_self
#print axioms slope_regression_prior_bound

end

end FormalSLT.Examples.CheckGeneralObservationInfiniteEmpiricalBernstein
