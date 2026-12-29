/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierRisk

/-! # Precommitted horizon comparisons for verified reports

The horizon and protocol must be fixed before collecting the sample. These
Hoeffding comparisons have separate events from the anytime guarantees.
-/

namespace FormalSLT.Applications.VerifiedBrierFixed

open MeasureTheory FormalSLT.Statistics
open VerifiedBrierEndpoint VerifiedBrierRows VerifiedBrierRisk
open IidBrierRiskCertificate EnsembleBrierRisk

variable {K scale n : ℕ}

private def radius (card n : ℕ) (δ : ℚ) : ℚ :=
  sqrtUp (logBound (2 * card / δ) / (2 * n))

/-- The v0.5.0 grid-rounded fixed-horizon upper endpoint. Use the number of
models for selection and the number of ordered pairs for a blend. -/
def upper (card n : ℕ) (δ observed : ℚ) : ℚ :=
  roundUp (observed + radius card n δ)

private theorem le_upper (card n : ℕ) (δ m : ℚ) :
    (m : ℝ) + radius card n δ ≤ (upper card n δ m : ℝ) := by
  rw [← Rat.cast_add]
  exact Rat.cast_le.mpr (le_roundUp _)

private theorem radius_spec {card : ℕ} (hc : 0 < card) (hn : 0 < n) {δ : ℚ}
    (hd : 0 < δ) :
    0 ≤ (radius card n δ : ℝ) ∧
    Real.log (2 * card / (δ : ℝ)) ≤ 2 * n * (radius card n δ : ℝ) ^ 2 := by
  refine ⟨Rat.cast_nonneg.mpr (sqrtUp_nonneg _), ?_⟩
  have hlog := logBound_sound (2 * card / δ) (by positivity)
  have hsq : logBound (2 * card / δ) ≤ 2 * n * radius card n δ ^ 2 := by
    rw [mul_comm (2 * (n : ℚ)), ← div_le_iff₀ (by positivity)]
    exact sqrtUp_sq _
  have hr := hlog.trans (Rat.cast_le.mpr hsq)
  push_cast at hr
  exact hr

private theorem lift_event (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) {δ : ℝ} {E : Set (Fin n → Observation K)}
    (hm : MeasurableSet E)
    (hp : Measure.pi (fun _ : Fin n ↦ μ.map (observe hs)) E ≤ ENNReal.ofReal δ) :
    let f := fun (x : Fin n → Row K scale) (i : Fin n) ↦ observe hs (x i)
    MeasurableSet (f ⁻¹' E) ∧ Measure.pi (fun _ : Fin n ↦ μ) (f ⁻¹' E) ≤ ENNReal.ofReal δ := by
  have ho : Measurable (observe (K := K) hs) := measurable_of_finite _
  have hf : Measurable (fun (x : Fin n → Row K scale) (i : Fin n) ↦ observe hs (x i)) :=
    measurable_pi_lambda _ (fun i ↦ ho.comp (measurable_pi_apply i))
  have hmap : (Measure.pi (fun _ : Fin n ↦ μ)).map (fun x i ↦ observe hs (x i)) =
      Measure.pi (fun _ : Fin n ↦ μ.map (observe hs)) :=
    Measure.pi_map_pi (fun _ ↦ ho.aemeasurable)
  refine ⟨hm.preimage hf, ?_⟩
  rw [← Measure.map_apply hf hm, hmap]
  exact hp

private theorem mean_ofFn {Z : Type*} (x : Fin n → Z) (f : Z → ℝ) :
    sampleMean (fun a : Fin (List.ofFn x).length ↦ f ((List.ofFn x).get a)) =
      sampleMean (fun i ↦ f (x i)) := by
  unfold sampleMean
  rw [← List.sum_ofFn, List.ofFn_comp' (List.ofFn x).get f,
      List.ofFn_get, List.map_ofFn, List.sum_ofFn, List.length_ofFn]
  rfl

/-- At a fixed horizon one event covers the selected column of any accepted report. -/
theorem fixed_selected_sound [NeZero K] (n : ℕ) (hn : 0 < n)
    (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (bound : Endpoint := cap) :
    ∃ E : Set (Fin n → Row K scale), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ c : Selection K, checkSelected (List.ofFn x) δ c bound = true →
        (∫ z, brier c.index z ∂(μ.map (observe hs))) ≤ (upper K n δ c.observed : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨ht, hw⟩ := radius_spec (NeZero.pos K) hn hd
  obtain ⟨E, hm, hp, hg⟩ := fixedClass_event hn (μ.map (observe hs)) brier
    brier_measurable brier_mem_Icc (δ := (δ : ℝ)) (by exact_mod_cast hd)
    ht (by simpa only [Fintype.card_fin] using hw)
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx c h
  have he := (selected_observed _ hs δ c h).1
  dsimp only at he
  rw [mean_ofFn x (fun r ↦ brier c.index (observe hs r))] at he
  apply (hg (fun i ↦ observe hs (x i)) hx c.index).trans
  rw [he]
  exact le_upper _ _ _ _

/-- At a fixed horizon one event covers every accepted convex blend. -/
theorem fixed_blend_sound [NeZero K] (n : ℕ) (hn : 0 < n)
    (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (bound : Endpoint := cap) :
    ∃ E : Set (Fin n → Row K scale), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ c : Blend K, checkBlend (List.ofFn x) δ c bound = true →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (upper (K * K) n δ c.observed : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨ht, hw⟩ := radius_spec (Nat.mul_pos (NeZero.pos K) (NeZero.pos K)) hn hd
  obtain ⟨E, hm, hp, hg⟩ := fixed_blend_event hn (μ.map (observe hs)) (δ := (δ : ℝ))
    (by exact_mod_cast hd) ht hw
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx c h
  obtain ⟨hw', he⟩ := blend_observed _ hs δ c h
  rw [mean_ofFn x (fun r ↦ blendLoss c.pmf (observe hs r))] at he
  have hmatch : Matches (fun a : Fin n ↦ observe hs (x a)) scale (pairs (List.ofFn x)) := by
    intro i j
    have hb := pairs_match (List.ofFn x) hs i j
    rw [List.ofFn_comp' (List.ofFn x).get (fun r ↦ pairLoss (i, j) (observe hs r)),
      List.ofFn_get] at hb
    simpa only [List.map_ofFn, Function.comp_def] using hb
  apply (hg (fun i ↦ observe hs (x i)) hx scale _ hmatch c.pmf hw').trans
  rw [← blend_sample_mean hn hmatch hw', he]
  exact le_upper _ _ _ _

end FormalSLT.Applications.VerifiedBrierFixed
