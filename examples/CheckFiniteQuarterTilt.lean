/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.FiniteQuarterTilt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Two losses after selection

For any pair of bounded measurable losses, the same event protects both
losses and all sample sizes. At 4,096 observations the displayed conditions
on the selected loss imply a population mean below 0.07. This is a
conditional numerical check and makes no assumption about a particular CSV.
-/

open MeasureTheory
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.FiniteQuarterTilt

#check @exists_uniform_event
#print axioms FormalSLT.PACBayes.FiniteQuarterTilt.exists_uniform_event

namespace FormalSLT.Examples.CheckFiniteQuarterTilt

private theorem endpoint_lt {m v : ℝ} (hm : m ≤ 61 / 1000) (hv : v ≤ 28 / 1000) :
    upper 2 4096 (1 / 20) m v < 7 / 100 := by
  have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h20 : Real.log (1 / (1 / 20 : ℝ)) ≤ Real.log ((2 : ℝ) ^ 5) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hn : Real.log 4096 = Real.log ((2 : ℝ) ^ 12) := by norm_num
  rw [Real.log_pow] at h20 hn
  unfold upper
  push_cast
  norm_num at h20 hn
  linarith

/-- The choice between the two losses may be made from the observed data. -/
theorem two_losses_at_4096 {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ell : Fin 2 → Z → ℝ) (hmeas : ∀ i, Measurable (ell i))
    (hunit : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal (1 / 20) ∧
      ∀ x ∉ E, ∀ i : Fin 2,
        sampleMean (fun k : Fin 4096 ↦ ell i (natSamplePrefix 4096 x k)) ≤ 61 / 1000 →
        sampleVarianceBessel (fun k : Fin 4096 ↦ ell i (natSamplePrefix 4096 x k)) ≤ 28 / 1000 →
        (∫ z, ell i z ∂μ) < 7 / 100 := by
  obtain ⟨E, hm, hp, h⟩ := exists_uniform_event μ ell hmeas hunit
    (δ := 1 / 20) (by norm_num)
  refine ⟨E, hm, hp, ?_⟩
  intro x hx i hmean hvar
  have hb := h x hx 4096 (by norm_num) i
  rw [Fintype.card_fin] at hb
  exact hb.trans (endpoint_lt hmean hvar)

#check @two_losses_at_4096
#print axioms two_losses_at_4096

end FormalSLT.Examples.CheckFiniteQuarterTilt
