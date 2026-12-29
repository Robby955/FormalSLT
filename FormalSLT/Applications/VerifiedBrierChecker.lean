/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierInput
import FormalSLT.Applications.VerifiedBrierRisk

/-! # From canonical CSV text to an accepted prediction report

Each theorem fixes the statistical procedure before choosing the exceptional set.
Within a procedure the recipient can check many reports on a growing stream.
The input model is a fixed ordered catalog of integer forecasts on one scale.
-/

namespace FormalSLT.Applications.VerifiedBrierChecker

open MeasureTheory FormalSLT.Statistics.ClassicalEstimation
open VerifiedBrierRows VerifiedBrierInput VerifiedBrierEndpoint VerifiedBrierRisk
open IidBrierRiskCertificate EnsembleBrierRisk

variable {K scale : ℕ}

/-- Reconstruct the rows and run the chosen closed check on them. A report never
supplies an executable predicate. The verifier selects it from its fixed protocol. -/
def verify (headers : List String) (text : String) (check : List (Row K scale) → Bool) :
    Except String (List (Row K scale)) := do
  let rs ← decode K scale headers text
  if check rs then return rs
  throw "The reported selection, weights, observed score or bound failed verification"

/-- Successful verification binds the exact submitted text to the rows checked. -/
theorem verify_ok {headers : List String} {text : String} {check : List (Row K scale) → Bool}
    {rs : List (Row K scale)} (h : verify headers text check = .ok rs) :
    encode headers rs = text ∧ 2 ≤ rs.length ∧ 0 < scale ∧ check rs = true := by
  unfold verify at h
  cases hd : decode K scale headers text with
  | error e => simp [hd, bind, Except.bind] at h
  | ok rows =>
    obtain ⟨he, hn, hs⟩ := decode_sound hd
    cases hc : check rows <;> simp [hd, hc, bind, Except.bind, pure, Except.pure] at h
    subst rs
    exact ⟨he, hn, hs, hc⟩

theorem verify_prefix {headers : List String} {rs rs' : List (Row K scale)}
    {check : List (Row K scale) → Bool}
    (h : verify headers (encode headers rs) check = .ok rs') :
    rs' = rs ∧ check rs = true := by
  obtain ⟨he, _, _, hc⟩ := verify_ok h
  have e := encode_injective headers he
  exact ⟨e, e ▸ hc⟩

def bessel (rs : List (Row K scale)) (i : Fin K) : ℚ :=
  let bs := bins rs i
  variance rs.length scale (IidBrierRiskCertificate.moment scale 1 bs)
    (IidBrierRiskCertificate.moment scale 2 bs)

theorem bessel_eq (rs : List (Row K scale)) (hs : 0 < scale) (hn : 2 ≤ rs.length) (i : Fin K) :
    (bessel rs i : ℝ) =
      sampleVarianceBessel (fun a : Fin rs.length ↦ brier i (observe hs (rs.get a))) := by
  have hm := variance_of_match (by omega : 0 < rs.length) (bins_match rs hs i)
  have hp := sampleVarianceBessel_nonneg hn (fun a : Fin rs.length ↦ brier i (observe hs (rs.get a)))
  rw [hm] at hp ⊢
  simp [bessel, variance, mean_eq]
  exact max_eq_right hp

/-- Simultaneous soundness for the selected model, including a data-chosen prefix.
The risk integral is over one fresh row with the same law as the sampled rows. -/
theorem selected_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Selection K, ∀ rs : List (Row K scale),
        verify headers (encode headers (prefixRows x n)) (fun rows ↦ checkSelected rows δ c) =
          .ok rs →
        (∫ z, brier c.index z ∂(μ.map (observe hs))) < (c.upper : ℝ) := by
  obtain ⟨E, hm, hp, hg⟩ := selected_sound μ hs δ hd hd'
  exact ⟨E, hm, hp, fun x hx n c _ h ↦ hg x hx n c (verify_prefix h).2⟩

/-- Simultaneous soundness over all accepted convex blends and reporting times. -/
theorem blend_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, ∀ rs : List (Row K scale),
        verify headers (encode headers (prefixRows x n)) (fun rows ↦ checkBlend rows δ c) =
          .ok rs →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (c.upper : ℝ) := by
  obtain ⟨E, hm, hp, hg⟩ := blend_sound μ hs δ hd hd'
  exact ⟨E, hm, hp, fun x hx n c _ h ↦ hg x hx n c (verify_prefix h).2⟩

end FormalSLT.Applications.VerifiedBrierChecker
