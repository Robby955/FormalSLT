/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.VerifiedBrierEndpoint
import FormalSLT.Applications.VerifiedBrierRows

/-! # Independent verification of anytime Brier risk reports

The only statistical data input is a sequence of bounded integer rows. The issuer
does not supply trusted moments, confidence penalties, square roots, or proof code.
For each fixed method a single exceptional set covers every prefix and report.
The two methods charge different catalog penalties and have separate events.
-/

namespace FormalSLT.Applications.VerifiedBrierRisk

open MeasureTheory FormalSLT.Statistics FormalSLT.PACBayesKL
open VerifiedBrierRows VerifiedBrierEndpoint IidBrierRiskCertificate EnsembleBrierRisk

variable {K scale : ℕ}

/- Apply the tail-recursive left fold when compiling moment calculations.
The row checker passes a bin per observation, so recursive right folds can
exhaust the interpreter stack even on moderately large prediction files. -/
private def columnMomentTR (scale p : ℕ) (bs : List Bin) : ℕ :=
  bs.foldl (fun acc b ↦ acc + b.count * b.errorUnits scale ^ (2 * p)) 0

private def pairMomentTR (p : ℕ) (bs : PairBins) : ℕ :=
  bs.foldl (fun acc b ↦ acc + b.2 * b.1 ^ p) 0

@[csimp] theorem columnMoment_eq_foldl : IidBrierRiskCertificate.moment = columnMomentTR := by
  funext scale p bs
  simp [IidBrierRiskCertificate.moment, columnMomentTR, List.sum_eq_foldl, List.foldl_map]

@[csimp] theorem pairMoment_eq_foldl : EnsembleBrierRisk.moment = pairMomentTR := by
  funext p bs
  simp [EnsembleBrierRisk.moment, pairMomentTR, List.sum_eq_foldl, List.foldl_map]

structure Selection (K : ℕ) where
  index : Fin K
  observed : ℚ
  upper : ℚ

structure Blend (K : ℕ) where
  weights : Fin K → ℚ
  observed : ℚ
  upper : ℚ

def score (rs : List (Row K scale)) (i : Fin K) : ℚ :=
  mean rs.length scale (IidBrierRiskCertificate.moment scale 1 (bins rs i))

/-- A rational upper endpoint from catalog size, length, scale, two moments and δ.
The verifier fixes this function. No certificate provides executable code. -/
abbrev Endpoint := ℕ → ℕ → ℕ → ℕ → ℕ → ℚ → ℚ

def selectedUpper (rs : List (Row K scale)) (δ : ℚ) (i : Fin K)
    (bound : Endpoint := cap) : ℚ :=
  let bs := bins rs i
  bound K rs.length scale (IidBrierRiskCertificate.moment scale 1 bs)
    (IidBrierRiskCertificate.moment scale 2 bs) δ

/-- Select the first empirical minimizer, in the fixed column order. -/
def checkSelected (rs : List (Row K scale)) (δ : ℚ) (c : Selection K)
    (bound : Endpoint := cap) : Bool :=
  decide (0 < scale ∧ 2 ≤ rs.length ∧ 0 < δ ∧ δ < 1 ∧
    c.observed = score rs c.index ∧
    (∀ i, c.observed ≤ score rs i ∧ (i < c.index → c.observed < score rs i)) ∧
    c.upper = selectedUpper rs δ c.index bound)

def pairMean (rs : List (Row K scale)) (i j : Fin K) : ℚ :=
  mean rs.length scale (EnsembleBrierRisk.moment 1 (pairs rs i j))

def pairUpper (rs : List (Row K scale)) (δ : ℚ) (i j : Fin K)
    (bound : Endpoint := cap) : ℚ :=
  let bs := pairs rs i j
  bound (K*K) rs.length scale (EnsembleBrierRisk.moment 1 bs)
    (EnsembleBrierRisk.moment 2 bs) δ

def pool (w : Fin K → ℚ) (u : Fin K → Fin K → ℚ) : ℚ :=
  ∑ i, ∑ j, w i * w j * u i j

def checkBlend (rs : List (Row K scale)) (δ : ℚ) (c : Blend K)
    (bound : Endpoint := cap) : Bool :=
  decide (0 < scale ∧ 2 ≤ rs.length ∧ 0 < δ ∧ δ < 1 ∧
    (∀ i, 0 ≤ c.weights i) ∧ ∑ i, c.weights i = 1 ∧
    c.observed = pool c.weights (pairMean rs) ∧
    c.upper = roundUp (pool c.weights (fun i j ↦ pairUpper rs δ i j bound)))

/-- Check an additional global-minimum claim on the two-model objective.
Ties between minimizers are harmless. -/
def checkOptimal (rs : List (Row 2 scale)) (δ : ℚ) (c : Blend 2)
    (bound : Endpoint := cap) : Bool :=
  let u := fun i j ↦ pairUpper rs δ i j bound
  let w := c.weights
  checkBlend rs δ c bound && decide (u 0 1 = u 1 0 ∧ (
    (w 0 = 1 ∧ u 0 0 ≤ u 1 1 ∧ u 0 0 ≤ u 0 1) ∨
    (w 0 = 0 ∧ u 1 1 ≤ u 0 0 ∧ u 1 1 ≤ u 0 1) ∨
    (0 ≤ u 0 0 - 2*u 0 1 + u 1 1 ∧
      (u 0 0 - 2*u 0 1 + u 1 1) * w 0 = u 1 1 - u 0 1)))

noncomputable def Blend.pmf (c : Blend K) (i : Fin K) : ℝ := c.weights i

theorem pmf_ok {rs : List (Row K scale)} {δ : ℚ} {c : Blend K}
    {bound : Endpoint} (h : checkBlend rs δ c bound = true) : IsPMF c.pmf := by
  obtain ⟨_, _, _, _, hw, hs, _, _⟩ := of_decide_eq_true h
  constructor
  · intro i
    exact Rat.cast_nonneg.mpr (hw i)
  · simpa only [Blend.pmf, Rat.cast_sum, Rat.cast_one] using congrArg Rat.cast (α := ℚ) (β := ℝ) hs

theorem optimal_sound (rs : List (Row 2 scale)) (δ : ℚ) (c : Blend 2)
    {bound : Endpoint} (h : checkOptimal rs δ c bound = true) :
    checkBlend rs δ c bound = true ∧
      ∀ v : Fin 2 → ℝ, IsPMF v →
        combine c.pmf (fun i j ↦ (pairUpper rs δ i j bound : ℝ)) ≤
        combine v (fun i j ↦ (pairUpper rs δ i j bound : ℝ)) := by
  obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hs, hc⟩ := of_decide_eq_true ha
  refine ⟨hb, optimal_two (pmf_ok hb) (by exact_mod_cast hs) ?_⟩
  unfold Blend.pmf
  exact_mod_cast hc

theorem pool_eq (w : Fin K → ℚ) (u : Fin K → Fin K → ℚ) :
    (pool w u : ℝ) = combine (fun i ↦ w i) (fun i j ↦ u i j) := by
  simp only [pool, combine, Rat.cast_sum, Rat.cast_mul]

private theorem score_eq (rs : List (Row K scale)) (hs : 0 < scale)
    (i : Fin K) :
    sampleMean (fun a : Fin rs.length ↦ brier i (observe hs (rs.get a))) = (score rs i : ℝ) := by
  rw [mean_of_match (bins_match rs hs i)]
  exact (mean_eq _ _ _).symm

theorem selected_observed (rs : List (Row K scale)) (hs : 0 < scale) (δ : ℚ)
    (c : Selection K) (h : checkSelected rs δ c bound = true) :
    let m := fun i ↦ sampleMean (fun a : Fin rs.length ↦ brier i (observe hs (rs.get a)))
    m c.index = (c.observed : ℝ) ∧ ∀ i, (c.observed : ℝ) ≤ m i ∧
      (i < c.index → (c.observed : ℝ) < m i) := by
  obtain ⟨_, _, _, _, he, hi, _⟩ := of_decide_eq_true h
  simp only [score_eq rs hs, Rat.cast_le, Rat.cast_lt, Rat.cast_inj]
  exact ⟨he.symm, hi⟩

theorem blend_observed (rs : List (Row K scale)) (hs : 0 < scale) (δ : ℚ)
    (c : Blend K) (h : checkBlend rs δ c bound = true) :
    IsPMF c.pmf ∧ sampleMean (fun a : Fin rs.length ↦ blendLoss c.pmf (observe hs (rs.get a))) =
      (c.observed : ℝ) := by
  obtain ⟨_, hn, _, _, _, _, he, _⟩ := of_decide_eq_true h
  refine ⟨pmf_ok h, ?_⟩
  rw [blend_sample_mean (by omega : 0 < rs.length) (pairs_match rs hs) (pmf_ok h),
      he, pool_eq]
  simp only [pairMean, mean_eq]
  rfl

def prefixRows (x : ℕ → Row K scale) (n : ℕ) : List (Row K scale) :=
  List.ofFn (fun a : Fin n ↦ x a)

theorem lift_event (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) {δ : ℝ} {E : Set (ℕ → Observation K)}
    (hm : MeasurableSet E)
    (hp : Measure.infinitePi (fun _ : ℕ ↦ μ.map (observe hs)) E ≤ ENNReal.ofReal δ) :
    let f := fun (x : ℕ → Row K scale) (i : ℕ) ↦ observe hs (x i)
    MeasurableSet (f ⁻¹' E) ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) (f ⁻¹' E) ≤ ENNReal.ofReal δ := by
  have ho : Measurable (observe (K := K) hs) := measurable_of_finite _
  have hf : Measurable (fun (x : ℕ → Row K scale) (i : ℕ) ↦ observe hs (x i)) :=
    measurable_pi_lambda _ (fun i ↦ ho.comp (measurable_pi_apply i))
  refine ⟨hm.preimage hf, ?_⟩
  rw [← Measure.map_apply hf hm, Measure.infinitePi_map_pi _ (fun _ ↦ ho)]
  exact hp

/-- One event for the entire selected-model protocol on integer observations.
There is no external hypothesis that an issuer's summaries match the data. -/
theorem selected_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Selection K, checkSelected (prefixRows x n) δ c = true →
        (∫ z, brier c.index z ∂(μ.map (observe hs))) < (c.upper : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨E, hm, hp, hg⟩ := anytime_event (μ.map (observe hs)) (δ := (δ : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hd')
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx n c h
  let rs := prefixRows x n
  have hlen : rs.length = n := List.length_ofFn
  obtain ⟨_, hn, _, _, _, _, he⟩ := of_decide_eq_true h
  have hn' : 2 ≤ n := by simpa only [prefixRows, List.length_ofFn] using hn
  have hb := bins_match rs hs c.index
  rw [List.ofFn_comp' rs.get (fun r ↦ brier c.index (observe hs r)), List.ofFn_get] at hb
  have hmatch : (List.ofFn (fun a : Fin n ↦ brier c.index (observe hs (x a)))).Perm
      (losses scale (bins rs c.index)) := by
    simpa only [rs, prefixRows, List.map_ofFn, Function.comp_def] using hb
  apply hg (fun i ↦ observe hs (x i)) hx n hn' c.index scale _ _ hmatch
  rw [he]
  unfold selectedUpper AnytimeBound
  rw [show (prefixRows x n).length = n from hlen]
  exact cap_sound _ _ _ _ _ _ (NeZero.pos K) hn' hd hd'

/-- One event for all accepted convex weights on all prefixes. In particular, it
covers reports that additionally pass the two-model optimality check. -/
theorem blend_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (hd' : δ < 1) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, checkBlend (prefixRows x n) δ c = true →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) ≤ (c.upper : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨E, hm, hp, hg⟩ := anytime_blend_event (μ.map (observe hs)) (δ := (δ : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hd')
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx n c h
  let rs := prefixRows x n
  have hlen : rs.length = n := List.length_ofFn
  obtain ⟨_, hn, _, _, _, _, _, he⟩ := of_decide_eq_true h
  have hn' : 2 ≤ n := by simpa only [prefixRows, List.length_ofFn] using hn
  have hmatch : Matches (fun a : Fin n ↦ observe hs (x a)) scale (pairs rs) := by
    intro i j
    have hb := pairs_match rs hs i j
    rw [List.ofFn_comp' rs.get (fun r ↦ pairLoss (i, j) (observe hs r)), List.ofFn_get] at hb
    simpa only [rs, prefixRows, List.map_ofFn, Function.comp_def] using hb
  have hu (i j : Fin K) :
      PairBound K n scale (pairs rs i j) δ (pairUpper rs δ i j) := by
    unfold pairUpper PairBound
    rw [hlen]
    exact cap_sound _ _ _ _ _ _ (Nat.mul_pos (NeZero.pos K) (NeZero.pos K)) hn' hd hd'
  refine (hg (fun i ↦ observe hs (x i)) hx n hn' scale _ hmatch _ hu c.pmf (pmf_ok h)).trans ?_
  rw [he]
  have hround := Rat.cast_le (K := ℝ) |>.mpr (le_roundUp (pool c.weights (fun i j ↦ pairUpper rs δ i j)))
  rw [pool_eq] at hround
  exact hround

end FormalSLT.Applications.VerifiedBrierRisk
