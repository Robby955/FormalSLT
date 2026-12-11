import StatsMLlib.LearningTheory.PACBayes.GibbsPosterior
import FormalSLT.PACBayes.GeneralObservationGibbsPosterior

/-! A time-uniform risk bound for the Gibbs posterior defined by StatsMLlib. -/

open MeasureTheory
open FormalSLT.Statistics FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch

namespace GibbsExample

variable {Θ Z : Type*}

private theorem sampleMean_eq_empiricalRisk (loss : Θ → Z → ℝ)
    (n : ℕ) (x : ℕ → Z) (θ : Θ) :
    sampleMean (fun k : Fin n ↦ loss θ (natSamplePrefix n x k)) =
      empiricalRisk n loss (natSamplePrefix n x) θ := by
  simp only [sampleMean, empiricalRisk, div_eq_inv_mul]

variable [MeasurableSpace Θ]

/-- Both libraries tilt the same prior by minus inverse temperature times empirical risk. -/
theorem gibbsPosterior_eq (prior : Measure Θ) (loss : Θ → Z → ℝ)
    (n : ℕ) (β : ℝ) (x : ℕ → Z) :
    FormalSLT.PACBayes.GeneralObservationGibbsPosterior.gibbsPosterior prior loss n β x =
      ProbabilityTheory.gibbsPosterior prior β (empiricalRisk n loss (natSamplePrefix n x)) := by
  unfold FormalSLT.PACBayes.GeneralObservationGibbsPosterior.gibbsPosterior
    ProbabilityTheory.gibbsPosterior
  apply congrArg (fun f : Θ → ℝ ↦ prior.tilted f)
  funext θ
  simp only [FormalSLT.PACBayes.GeneralObservationGibbsPosterior.gibbsTilt,
    sampleMean_eq_empiricalRisk]

variable [MeasurableSpace Z]

/-- On one event of iid paths, the StatsMLlib posterior satisfies the empirical-Bernstein
risk bound at every sample size from two onward and every inverse temperature. -/
theorem gibbsPosterior_risk_all_times (μ : Measure Z) [IsProbabilityMeasure μ]
    (prior : Measure Θ) [IsProbabilityMeasure prior] (loss : Θ → Z → ℝ)
    (hmeas : Measurable (Function.uncurry loss)) (hunit : ∀ θ z, loss θ z ∈ Set.Icc 0 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, 2 ≤ n → ∀ β : ℝ,
        let S := natSamplePrefix n x
        let ρ := ProbabilityTheory.gibbsPosterior prior β (empiricalRisk n loss S)
        let V := ∫ θ, sampleVarianceBessel (fun k ↦ loss θ (S k)) ∂ρ
        let L := continuousInfiniteEmpiricalBernsteinComplexity n δ prior ρ
        (∫ θ, populationRisk loss μ id θ ∂ρ) <
          (∫ θ, empiricalRisk n loss S θ ∂ρ) +
            (5 / 2 : ℝ) * Real.sqrt (V * L / n) + 5 * L / n := by
  simpa only [gibbsPosterior_eq, sampleMean_eq_empiricalRisk, populationRisk, id_eq] using
    FormalSLT.PACBayes.GeneralObservationGibbsPosterior.exists_gibbsPosteriorEmpiricalBernstein_event
      μ prior hmeas hunit hδ hδ'

/-- Brier loss for two binary forecasters. The forecasts are 1/4 and 3/4. -/
noncomputable def brierLoss (h y : Bool) : ℝ :=
  ((if h then (3 / 4 : ℝ) else 1 / 4) - (if y then (1 : ℝ) else 0)) ^ 2

/-- At any observed prefix the analyst may choose an inverse temperature using that prefix.
The same exceptional event works for every such choice and every sample size. -/
theorem brier_risk_after_tuning (μ prior : Measure Bool) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure prior] {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ E : Set (ℕ → Bool), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, 2 ≤ n → ∀ tune : (Fin n → Bool) → ℝ,
        let S := natSamplePrefix n x
        let ρ := ProbabilityTheory.gibbsPosterior prior (tune S) (empiricalRisk n brierLoss S)
        let V := ∫ θ, sampleVarianceBessel (fun k ↦ brierLoss θ (S k)) ∂ρ
        let L := continuousInfiniteEmpiricalBernsteinComplexity n δ prior ρ
        (∫ θ, populationRisk brierLoss μ id θ ∂ρ) <
          (∫ θ, empiricalRisk n brierLoss S θ ∂ρ) +
            (5 / 2 : ℝ) * Real.sqrt (V * L / n) + 5 * L / n := by
  have hunit : ∀ θ y, brierLoss θ y ∈ Set.Icc 0 1 := by
    intro θ y
    cases θ <;> cases y <;> norm_num [brierLoss, Set.mem_Icc]
  obtain ⟨E, hm, hp, h⟩ :=
    gibbsPosterior_risk_all_times μ prior brierLoss Measurable.of_discrete hunit hδ hδ'
  exact ⟨E, hm, hp, fun x hx n hn tune ↦ h x hx n hn (tune (natSamplePrefix n x))⟩

end GibbsExample

/-- info: 'GibbsExample.gibbsPosterior_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GibbsExample.gibbsPosterior_eq

/-- info: 'GibbsExample.gibbsPosterior_risk_all_times' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GibbsExample.gibbsPosterior_risk_all_times

/-- info: 'GibbsExample.brier_risk_after_tuning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms GibbsExample.brier_risk_after_tuning
