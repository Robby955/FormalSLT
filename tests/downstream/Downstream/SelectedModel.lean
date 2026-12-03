import FormalSLT.PACBayes

/-!
# Choosing between two scored models at every sample size

Each observation carries a loss in `[0,1]` for each of two models, for
example the squared error of two forecasters on one item.  The observations
are independent draws from one arbitrary law.  At each sample size, choose the
model with the lower observed mean loss.  One event of probability at most
`δ` bounds the risk of the chosen model at every sample size `n ≥ 2`.
-/

open MeasureTheory
open FormalSLT.Statistics FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationFiniteHypothesis

namespace Downstream.SelectedModel

/-- Ties go to the model indexed by `false`. -/
noncomputable def lowerLossModel {Z : Type*} (loss : Bool → Z → ℝ)
    (x : ℕ → Z) (n : ℕ) : Bool :=
  decide (sampleMean (fun j : Fin n ↦ loss true (natSamplePrefix n x j)) <
    sampleMean (fun j : Fin n ↦ loss false (natSamplePrefix n x j)))

/-- One event covers every sample size `n ≥ 2`.  The selected model pays
`log 2` against the uniform two-model prior. -/
theorem selectedRiskBound {Z : Type*} [MeasurableSpace Z]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (loss : Bool → Z → ℝ) (hloss_meas : ∀ b, Measurable (loss b))
    (hloss : ∀ b z, loss b z ∈ Set.Icc (0 : ℝ) 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ_one : δ < 1) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal δ ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        let b := lowerLossModel loss x n
        let complexity := Real.log 2 +
          Real.log
            ((((Nat.log 2 n : ℕ) : ℝ) *
                (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / δ)
        (∫ z, loss b z ∂mu) <
          sampleMean (fun j : Fin n ↦ loss b (natSamplePrefix n x j)) +
            (5 / 2 : ℝ) * Real.sqrt
              (sampleVarianceBessel
                  (fun j : Fin n ↦ loss b (natSamplePrefix n x j)) *
                complexity / (n : ℝ)) +
            5 * complexity / (n : ℝ) := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_uniformSelectedHypothesisEmpiricalBernstein_event
      mu loss hloss_meas hloss hδ hδ_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn
  have h := hE x hx n hn (lowerLossModel loss x n)
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

end Downstream.SelectedModel
