/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierChecker
import FormalSLT.Applications.SharpLog
import FormalSLT.PACBayes.FiniteQuarterTilt

/-! # A predeclared quarter tilt for Brier reports

The fixed tilt avoids the epoch penalty of the stitched endpoint. Its variance
term can persist for large samples. Choose the procedure before observation.
Each theorem gives one event for every accepted report of its procedure.
-/

namespace FormalSLT.Applications.QuarterBrier

open MeasureTheory FormalSLT.PACBayes.FiniteQuarterTilt
open VerifiedBrierRows VerifiedBrierRisk VerifiedBrierChecker VerifiedBrierEndpoint
open IidBrierRiskCertificate EnsembleBrierRisk VerifiedBrierInput

/-- Evaluate the forward inequality from integer moments and round once at the end. -/
def endpoint (K n scale first second : ℕ) (δ : ℚ) : ℚ :=
  roundUp (mean n scale first +
    4 * (SharpLog.logBound K + SharpLog.logBound (1 / δ)) / n +
    (variance n scale first second + (2 + SharpLog.logBound n) / (4 * n)) / 6)

theorem endpoint_sound (K n scale first second : ℕ) (δ : ℚ)
    (hk : 0 < K) (hn : 2 ≤ n) (hd : 0 < δ) :
    upper K n δ (columnMean n scale first) (columnVariance n scale first second) ≤
      (endpoint K n scale first second δ : ℝ) := by
  have hn' : 0 < n := by omega
  have hklog := SharpLog.logBound_sound K (by positivity)
  have hdlog := SharpLog.logBound_sound (1 / δ) (by positivity)
  have hnlog := SharpLog.logBound_sound n (by positivity)
  push_cast at hklog hdlog hnlog
  have hv : columnVariance n scale first second ≤ (variance n scale first second : ℝ) := by
    simp [variance, columnVariance, mean_eq]
  unfold endpoint upper
  apply le_trans _ (Rat.cast_le (K := ℝ) |>.mpr (le_roundUp _))
  push_cast
  rw [mean_eq]
  gcongr

variable {K scale : ℕ}

theorem selected_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Selection K, ∀ rs : List (Row K scale),
        verify headers (encode headers (prefixRows x n)) (fun rows ↦ checkSelected rows δ c endpoint) =
          .ok rs →
        (∫ z, brier c.index z ∂(μ.map (observe hs))) < (c.upper : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨E, hm, hp, hg⟩ := exists_uniform_event (μ.map (observe hs)) brier
    brier_measurable brier_mem_Icc (δ := (δ : ℝ)) (by exact_mod_cast hd)
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx n c _ hcheck
  have h := (verify_prefix hcheck).2
  let rs := prefixRows x n
  have hlen : rs.length = n := List.length_ofFn
  obtain ⟨_, hn, _, _, _, _, he⟩ := of_decide_eq_true h
  have hn' : 2 ≤ n := by simpa only [prefixRows, List.length_ofFn] using hn
  have hb := bins_match rs hs c.index
  rw [List.ofFn_comp' rs.get (fun r ↦ brier c.index (observe hs r)), List.ofFn_get] at hb
  have hmatch : (List.ofFn (fun a : Fin n ↦ brier c.index (observe hs (x a)))).Perm
      (losses scale (bins rs c.index)) := by
    simpa only [rs, prefixRows, List.map_ofFn, Function.comp_def] using hb
  have hi := hg (fun i ↦ observe hs (x i)) hx n hn' c.index
  simp only [FormalSLT.PACBayes.InfiniteProductMeasureBridge.natSamplePrefix,
    Fintype.card_fin, mean_of_match hmatch, variance_of_match (by omega : 0 < n) hmatch] at hi
  rw [he]
  unfold selectedUpper
  rw [show (prefixRows x n).length = n from hlen]
  exact hi.trans_le (endpoint_sound _ _ _ _ _ _ (NeZero.pos K) hn' hd)

theorem blend_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, ∀ rs : List (Row K scale),
        verify headers (encode headers (prefixRows x n)) (fun rows ↦ checkBlend rows δ c endpoint) =
          .ok rs →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (c.upper : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨E, hm, hp, hg⟩ := exists_uniform_event (μ.map (observe hs)) pairLoss
    pair_measurable pair_mem (δ := (δ : ℝ)) (by exact_mod_cast hd)
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx n c _ hcheck
  have h := (verify_prefix hcheck).2
  let rs := prefixRows x n
  have hlen : rs.length = n := List.length_ofFn
  obtain ⟨_, hn, _, _, _, _, _, he⟩ := of_decide_eq_true h
  have hn' : 2 ≤ n := by simpa only [prefixRows, List.length_ofFn] using hn
  have hmatch : Matches (fun a : Fin n ↦ observe hs (x a)) scale (pairs rs) := by
    intro i j
    have hb := pairs_match rs hs i j
    rw [List.ofFn_comp' rs.get (fun r ↦ pairLoss (i, j) (observe hs r)), List.ofFn_get] at hb
    simpa only [rs, prefixRows, List.map_ofFn, Function.comp_def] using hb
  let u := fun i j ↦ pairUpper rs δ i j endpoint
  have hu (i j : Fin K) : (∫ z, pairLoss (i, j) z ∂(μ.map (observe hs))) ≤ (u i j : ℝ) := by
    obtain ⟨ha, hv⟩ := statistics (by omega : 0 < n) (hmatch i j)
    have hp := hg (fun t ↦ observe hs (x t)) hx n hn' (i, j)
    simp only [FormalSLT.PACBayes.InfiniteProductMeasureBridge.natSamplePrefix,
      Fintype.card_prod, Fintype.card_fin, ha, hv] at hp
    unfold u pairUpper
    rw [hlen]
    exact hp.le.trans (endpoint_sound _ _ _ _ _ _ (Nat.mul_pos (NeZero.pos K) (NeZero.pos K)) hn' hd)
  refine (blend_risk_le _ (pmf_ok h) hu).trans ?_
  rw [he]
  have hr := Rat.cast_le (K := ℝ) |>.mpr (le_roundUp (pool c.weights u))
  rw [pool_eq] at hr
  exact hr

end FormalSLT.Applications.QuarterBrier
