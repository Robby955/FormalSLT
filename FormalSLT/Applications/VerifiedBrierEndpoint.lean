/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.IidBrierRiskCertificate
import Mathlib.Data.Nat.Sqrt

/-! # Executable upper bounds for iid Brier loss

The verifier computes the log ceilings and rounded square roots directly from the
row moments. The choice of dyadic exponent only affects tightness. Soundness uses
the exact factorization of a positive rational for *any* exponent.
-/

namespace FormalSLT.Applications.VerifiedBrierEndpoint

open FormalSLT.Applications.IidBrierRiskCertificate

/-- Exact empirical mean from the sum of the loss numerators. -/
def mean (n scale first : ℕ) : ℚ :=
  (first : ℚ) / (scale : ℚ) ^ 2 / n

theorem mean_eq (n scale first : ℕ) :
    (mean n scale first : ℝ) = columnMean n scale first := by
  simp [mean, columnMean]

/-- Round up to the release's nonnegative grid of millionths. -/
def roundUp (q : ℚ) : ℚ := (⌈q * 1000000⌉₊ : ℚ) / 1000000

theorem le_roundUp (q : ℚ) : q ≤ roundUp q :=
  (le_div_iff₀ (by norm_num : (0 : ℚ) < 1000000)).mpr (Nat.le_ceil _)

private def sqrtCeil (x : ℚ) : ℕ :=
  let a := Nat.sqrt ⌊x⌋₊
  if x ≤ (a : ℚ) ^ 2 then a else a + 1

private theorem le_sq_sqrtCeil (x : ℚ) : x ≤ (sqrtCeil x : ℚ) ^ 2 := by
  unfold sqrtCeil
  dsimp only
  split
  · assumption
  · have h := Nat.lt_of_floor_lt (a := x) (Nat.lt_succ_sqrt' ⌊x⌋₊)
    rw [Nat.cast_pow] at h
    exact h.le

def sqrtUp (x : ℚ) : ℚ :=
  (sqrtCeil (x * 1000000 ^ 2) : ℚ) / 1000000

theorem sqrtUp_nonneg (x : ℚ) : 0 ≤ sqrtUp x := by
  unfold sqrtUp
  positivity

theorem sqrtUp_sq (x : ℚ) : x ≤ sqrtUp x ^ 2 := by
  unfold sqrtUp
  rw [div_pow, le_div_iff₀ (by norm_num)]
  exact le_sq_sqrtCeil _

def logBound (x : ℚ) : ℚ :=
  let k := Nat.log 2 ⌊x⌋₊
  k * (7 / 10 : ℚ) + (x / 2 ^ k - 1)

theorem logBound_sound (x : ℚ) (hx : 0 < x) :
    Real.log x ≤ (logBound x : ℝ) := by
  let k := Nat.log 2 ⌊x⌋₊
  apply log_le_witness (r := (x : ℝ) / 2 ^ k) k
  · positivity
  · field_simp
  · simp [logBound, CompactHalfTiltBrierCertificate.dyadicLogUpper, k]

private def complexity (K n : ℕ) (δ : ℚ) : ℚ :=
  let r : ℚ := Nat.log 2 n
  logBound K + logBound (r * (r + 1) ^ 2 / δ)

private theorem penalty_bounds (K n : ℕ) (δ : ℚ)
    (hk : 0 < K) (hn : 2 ≤ n) (hd : 0 < δ) (hd' : δ < 1) :
    0 ≤ penalty K n δ ∧ penalty K n δ ≤ (complexity K n δ : ℝ) := by
  have hr : 1 ≤ Nat.log 2 n := Nat.log_pos (by decide) hn
  have hr' : (1 : ℝ) ≤ Nat.log 2 n := by exact_mod_cast hr
  have hdR : (0 : ℝ) < δ := by exact_mod_cast hd
  have hl : (δ : ℝ) < 1 := by exact_mod_cast hd'
  constructor
  · apply add_nonneg (Real.log_nonneg (by exact_mod_cast hk : (1 : ℝ) ≤ K))
    apply Real.log_nonneg
    rw [le_div_iff₀ hdR, one_mul]
    exact hl.le.trans (one_le_mul_of_one_le_of_one_le hr' (one_le_pow₀ (by linarith)))
  · let r : ℚ := Nat.log 2 n
    have hrq : 0 < r := Nat.cast_pos.mpr hr
    have h := add_le_add (logBound_sound (K : ℚ) (by positivity))
        (logBound_sound (r * (r + 1) ^ 2 / δ) (by positivity))
    simpa [penalty, complexity, r] using h

def variance (n scale first second : ℕ) : ℚ :=
  max 0 (((second : ℚ) / (scale : ℚ) ^ 4 - n * mean n scale first ^ 2) / (n - 1 : ℚ))

/-- One-sided empirical Bernstein endpoint from a column's first and second raw
moments. For an ensemble, use the ordered-pair catalog size for `K`. -/
def cap (K n scale first second : ℕ) (δ : ℚ) : ℚ :=
  let U := complexity K n δ
  let s := sqrtUp (variance n scale first second * U / n)
  roundUp (mean n scale first + 5 / 2 * s + 5 * U / n)

theorem cap_sound (K n scale first second : ℕ) (δ : ℚ)
    (hk : 0 < K) (hn : 2 ≤ n) (hd : 0 < δ) (hd' : δ < 1) :
    columnMean n scale first +
        5 / 2 * Real.sqrt (columnVariance n scale first second * penalty K n δ / n) +
        5 * penalty K n δ / n ≤ (cap K n scale first second δ : ℝ) := by
  let v := variance n scale first second
  let U := complexity K n δ
  let x := v * U / n
  have hv : columnVariance n scale first second ≤ (v : ℝ) := by
    simp [v, variance, columnVariance, mean_eq]
  have hv0 : 0 ≤ (v : ℝ) := Rat.cast_nonneg.mpr (le_max_left _ _)
  obtain ⟨h0, hu⟩ := penalty_bounds K n δ hk hn hd hd'
  have hroot : Real.sqrt (columnVariance n scale first second * penalty K n δ / n) ≤
      (sqrtUp x : ℝ) := by
    apply (Real.sqrt_le_left (by unfold sqrtUp; positivity)).mpr
    have hs : (x : ℝ) ≤ (sqrtUp x : ℝ) ^ 2 := by exact_mod_cast sqrtUp_sq x
    apply le_trans _ hs
    rw [show (x : ℝ) = (v : ℝ) * U / n by simp [x]]
    exact div_le_div_of_nonneg_right (mul_le_mul hv hu h0 hv0) (Nat.cast_nonneg _)
  have hcap := (Rat.cast_le (K := ℝ)).mpr
    (le_roundUp (mean n scale first + 5 / 2 * sqrtUp x + 5 * U / n))
  apply le_trans _ hcap
  push_cast
  rw [mean_eq]
  gcongr

end FormalSLT.Applications.VerifiedBrierEndpoint
