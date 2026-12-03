import FormalSLT.PACBayes.GeneralObservationFiniteReduction

/-!
# Checks for the finite-observation theorem as a special case

`exists_continuousInfiniteEmpiricalBernstein_event_of_general` derives the
all-sample-size bound for a finite observation type from the theorem for a
general observation law.

The first check below confirms that its statement is exactly the statement of
`exists_continuousInfiniteEmpiricalBernstein_event`: the equation between the
two proofs type-checks only if both have the same type.

The second check instantiates the derived theorem for a two-point observation
type with the fair-coin mass function and the loss `ell θ z = θ` on `z = true`
and `1 - θ` on `z = false`, with `θ` in the unit interval.
-/

namespace FormalSLT.Examples.CheckGeneralObservationFiniteReduction

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayesKL
open FormalSLT.PACBayesFiniteProductMGF
open FormalSLT.PACBayes.FiniteEmpiricalVariance
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationFiniteReduction

noncomputable section

/-- The derived theorem and the finite-observation theorem have the same
statement. -/
theorem statement_eq :
    @exists_continuousInfiniteEmpiricalBernstein_event_of_general =
      @exists_continuousInfiniteEmpiricalBernstein_event :=
  rfl

/-- The fair-coin mass function on a two-point observation type. -/
def fairCoin (_z : Bool) : ℝ := 1 / 2

theorem fairCoin_isPMF : IsPMF fairCoin where
  nonneg _ := by unfold fairCoin; norm_num
  sum_one := by simp [fairCoin]

/-- The loss of the hypothesis `θ`: `θ` on `true` and `1 - θ` on `false`. -/
def coinLoss (θ : I) (z : Bool) : ℝ := if z then (θ : ℝ) else 1 - (θ : ℝ)

theorem coinLoss_stronglyMeasurable (z : Bool) :
    StronglyMeasurable (fun θ : I ↦ coinLoss θ z) := by
  cases z
  · exact (measurable_const.sub measurable_subtype_coe).stronglyMeasurable
  · exact measurable_subtype_coe.stronglyMeasurable

theorem coinLoss_mem_Icc (θ : I) (z : Bool) :
    coinLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  cases z
  · exact ⟨by simp [coinLoss, hθ.2], by simp [coinLoss, hθ.1]⟩
  · exact ⟨by simp [coinLoss, hθ.1], by simp [coinLoss, hθ.2]⟩

/-- The all-sample-size bound for the fair coin, obtained from the theorem for
a general observation law. -/
theorem fairCoin_allSampleSizes
    (prior : Measure I) [IsProbabilityMeasure prior]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Bool),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ fairCoin_isPMF.toPMF.toMeasure) E ≤
        ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ posterior : Measure I, IsProbabilityMeasure posterior →
          posterior ≪ prior →
          Integrable (llr posterior prior) posterior →
          (∫ θ, finitePopulationRisk fairCoin coinLoss θ ∂posterior) <
            (∫ θ, finiteEmpiricalRisk coinLoss θ (natSamplePrefix n x)
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                ((∫ θ, finiteEmpiricalVariance coinLoss θ (natSamplePrefix n x)
                  ∂posterior) *
                  continuousInfiniteEmpiricalBernsteinComplexity
                    n delta prior posterior / (n : ℝ)) +
              5 * continuousInfiniteEmpiricalBernsteinComplexity
                n delta prior posterior / (n : ℝ) :=
  exists_continuousInfiniteEmpiricalBernstein_event_of_general
    fairCoin fairCoin_isPMF prior coinLoss coinLoss_stronglyMeasurable
    coinLoss_mem_Icc hdelta hdelta_one

/-! ### Every public theorem of the module, then this file -/

#check measurable_uncurry_of_countable_observation
#check integral_toPMF_eq_finitePopulationRisk
#check sampleMean_eq_finiteEmpiricalRisk
#check exists_continuousInfiniteEmpiricalBernstein_event_of_general
#check statement_eq
#check fairCoin_isPMF
#check coinLoss_stronglyMeasurable
#check coinLoss_mem_Icc
#check fairCoin_allSampleSizes

#print axioms measurable_uncurry_of_countable_observation
#print axioms integral_toPMF_eq_finitePopulationRisk
#print axioms sampleMean_eq_finiteEmpiricalRisk
#print axioms exists_continuousInfiniteEmpiricalBernstein_event_of_general
#print axioms statement_eq
#print axioms fairCoin_isPMF
#print axioms coinLoss_stronglyMeasurable
#print axioms coinLoss_mem_Icc
#print axioms fairCoin_allSampleSizes

end

end FormalSLT.Examples.CheckGeneralObservationFiniteReduction
