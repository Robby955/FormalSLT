import FormalSLT.Applications.ProductBrier

/-! # Choosing a Brier bound after seeing the prefix

The original procedures split the failure probability equally. The product
blend theorem allows two positive budgets fixed in advance. Outside one exceptional
set, *either* accepted report is sound, even if the method or weights depend on the
observations. In particular one can return the smaller endpoint together with the
model or weights that produced it. Selection and blending are separate procedures.
-/

namespace FormalSLT.Applications.AdaptiveBrier

open MeasureTheory VerifiedBrierRows VerifiedBrierRisk VerifiedBrierInput VerifiedBrierChecker
open IidBrierRiskCertificate EnsembleBrierRisk

private theorem union_budget {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {E F : Set Ω} {δ : ℚ} (hd : 0 < δ)
    (hE : P E ≤ ENNReal.ofReal ((δ / 2 : ℚ) : ℝ))
    (hF : P F ≤ ENNReal.ofReal ((δ / 2 : ℚ) : ℝ)) :
    P (E ∪ F) ≤ ENNReal.ofReal (δ : ℝ) := by
  refine (measure_union_le E F).trans ((add_le_add hE hF).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  push_cast
  rw [add_halves]

variable {K scale : ℕ}

/-- One event covers both selected-model checkers at every prefix. -/
theorem selected_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Selection K, ∀ rs : List (Row K scale),
        (verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkSelected rows (δ / 2) c) = .ok rs ∨
         verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkSelected rows (δ / 2) c QuarterBrier.endpoint) = .ok rs) →
        (∫ z, brier c.index z ∂(μ.map (observe hs))) < (c.upper : ℝ) := by
  obtain ⟨E, he, pe, se⟩ := VerifiedBrierChecker.selected_text_sound μ hs (δ / 2)
    (by positivity) (by linarith) headers
  obtain ⟨F, hf, pf, sf⟩ := QuarterBrier.selected_text_sound μ hs (δ / 2) (by positivity) headers
  refine ⟨E ∪ F, he.union hf, union_budget _ hd pe pf, ?_⟩
  rintro x hx n c rs (h | h)
  · exact se x (fun hE ↦ hx (.inl hE)) n c rs h
  · exact sf x (fun hF ↦ hx (.inr hF)) n c rs h

/-- The reported weights may differ between methods. The chosen cap must travel
with the blend accepted by the corresponding checker. -/
theorem blend_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, ∀ rs : List (Row K scale),
        (verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkBlend rows (δ / 2) c) = .ok rs ∨
         verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkBlend rows (δ / 2) c QuarterBrier.endpoint) = .ok rs) →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (c.upper : ℝ) := by
  obtain ⟨E, he, pe, se⟩ := VerifiedBrierChecker.blend_text_sound μ hs (δ / 2)
    (by positivity) (by linarith) headers
  obtain ⟨F, hf, pf, sf⟩ := QuarterBrier.blend_text_sound μ hs (δ / 2) (by positivity) headers
  refine ⟨E ∪ F, he.union hf, union_budget _ hd pe pf, ?_⟩
  rintro x hx n c rs (h | h)
  · exact se x (fun hE ↦ hx (.inl hE)) n c rs h
  · exact sf x (fun hF ↦ hx (.inr hF)) n c rs h

/-- Reserve a positive budget for the stitched limit and use the rest for the
product posterior. Fix both budgets before observation. The result covers
either verified report, with its own weights, at any data-dependent prefix. -/
theorem product_blend_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δp δs : ℚ) (hp : 0 < δp) (hs' : 0 < δs) (ht : δp + δs < 1)
    (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal ((δp + δs : ℚ) : ℝ) ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, ∀ rs : List (Row K scale),
        (verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkBlend rows δp c (ProductBrier.endpoint K)) = .ok rs ∨
         verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkBlend rows δs c) = .ok rs) →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (c.upper : ℝ) := by
  obtain ⟨E, he, pe, se⟩ := ProductBrier.blend_text_sound μ hs δp hp headers
  obtain ⟨F, hf, pf, sf⟩ := VerifiedBrierChecker.blend_text_sound μ hs δs hs'
    (by linarith) headers
  refine ⟨E ∪ F, he.union hf, ?_, ?_⟩
  · refine (measure_union_le E F).trans ((add_le_add pe pf).trans ?_)
    rw [Rat.cast_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  · rintro x hx n c rs (h | h)
    · exact (se x (fun hE ↦ hx (.inl hE)) n c rs h).le
    · exact sf x (fun hF ↦ hx (.inr hF)) n c rs h

end FormalSLT.Applications.AdaptiveBrier
