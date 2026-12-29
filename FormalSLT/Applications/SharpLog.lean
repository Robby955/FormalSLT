/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log

/-! # A computable rational upper bound for the natural logarithm

Write `x = 2^k * t`. For `x ≥ 1`, the reduced argument `y = (t - 1) / (t + 1)`
lies in `[0, 1/3)`. Eight odd powers then suffice for a certified residual
error below `2 / 10^8`. Taking the minimum with the tangent bound preserves
the previous ceiling even for positive inputs below one.
-/

namespace FormalSLT.Applications.SharpLog

private def residual (t : ℚ) : ℚ :=
  let y := (t - 1) / (t + 1)
  min (t - 1) (2 * ((∑ i ∈ Finset.range 8, y ^ (2 * i + 1) / (2 * (i : ℚ) + 1)) +
    |y| ^ 17 / (1 - y ^ 2)))

/-- Dyadic log ceiling evaluated entirely in rational arithmetic. -/
def logBound (x : ℚ) : ℚ :=
  let k := Nat.log 2 ⌊x⌋₊
  k * (6931471808 / 10000000000 : ℚ) + residual (x / 2 ^ k)

private theorem reduced {t : ℝ} (ht : 0 < t) :
    let y := (t - 1) / (t + 1)
    |y| < 1 ∧ (1 + y) / (1 - y) = t := by
  dsimp only
  have hp : 0 < t + 1 := by positivity
  have hi : |(t - 1) / (t + 1)| < 1 := by
    rw [abs_div, abs_of_pos hp, div_lt_one hp, abs_lt]
    constructor <;> linarith
  refine ⟨hi, ?_⟩
  have hn := sub_pos.mpr (abs_lt.mp hi).2
  rw [div_eq_iff hn.ne']
  field_simp
  ring

private theorem residual_sound (t : ℚ) (ht : 0 < t) :
    Real.log t ≤ (residual t : ℝ) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨hy, heq⟩ := reduced ht'
  have h := (abs_le.mp (Real.sum_range_sub_log_div_le hy 8)).2
  rw [heq] at h
  unfold residual
  dsimp only
  push_cast
  refine le_min (Real.log_le_sub_one_of_pos ht') ?_
  rw [show 2 * 8 + 1 = 17 from rfl] at h
  linarith only [h]

/-- Every positive rational input has a sound ceiling, including arguments below one. -/
theorem logBound_sound (x : ℚ) (hx : 0 < x) :
    Real.log x ≤ (logBound x : ℝ) := by
  let k := Nat.log 2 ⌊x⌋₊
  have h := residual_sound (x / 2 ^ k) (by positivity)
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Real.log_div (by positivity) (by positivity),
    Real.log_pow] at h
  change Real.log x ≤ (((k : ℚ) * (6931471808 / 10000000000) + residual (x / 2 ^ k) : ℚ) : ℝ)
  push_cast
  apply (sub_le_iff_le_add').mp
  refine le_trans (sub_le_sub_left ?_ _) h
  exact mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le.trans (by norm_num)) (Nat.cast_nonneg _)

/-- The bound is never larger than the original dyadic tangent ceiling. -/
theorem logBound_le_legacy (x : ℚ) :
    logBound x ≤
      let k := Nat.log 2 ⌊x⌋₊
      k * (7 / 10 : ℚ) + (x / 2 ^ k - 1) := by
  unfold logBound residual
  dsimp only
  exact add_le_add (mul_le_mul_of_nonneg_left (by norm_num) (Nat.cast_nonneg _)) (min_le_left _ _)

private theorem residual_le (t : ℚ) (ht : 1 ≤ t) (ht' : t ≤ 2) :
    (residual t : ℝ) ≤ Real.log t + 2 / 10 ^ 8 := by
  have hl : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hu : (t : ℝ) ≤ 2 := by exact_mod_cast ht'
  obtain ⟨hy, heq⟩ := reduced (show (0 : ℝ) < t by linarith)
  let y := ((t : ℝ) - 1) / (t + 1)
  have hpos : (0 : ℝ) < t + 1 := by linarith
  have hy0 : 0 ≤ y := div_nonneg (sub_nonneg.mpr hl) hpos.le
  have hy3 : y ≤ 1 / 3 := (div_le_iff₀ hpos).mpr (by linarith)
  have h := Real.sum_range_le_log_div hy0 (abs_lt.mp hy).2 8
  rw [heq] at h
  have herr : |y| ^ 17 / (1 - y ^ 2) ≤ 1 / 10 ^ 8 := by
    rw [abs_of_nonneg hy0]
    calc
      _ ≤ (1 / 3 : ℝ) ^ 17 / (1 - (1 / 3) ^ 2) := by
        have hd : 0 < 1 - (1 / 3 : ℝ) ^ 2 := by norm_num
        gcongr
      _ ≤ _ := by norm_num
  unfold residual
  dsimp only
  push_cast
  refine (min_le_right _ _).trans ?_
  linarith only [h, herr]

/-- Explicit absolute excess for inputs at least one. The first term accounts
for the dyadic coefficient, and the second for the entire series remainder. -/
theorem logBound_le_log_add (x : ℚ) (hx : 1 ≤ x) :
    (logBound x : ℝ) ≤ Real.log x + (Nat.log 2 ⌊x⌋₊ : ℝ) * (5 / 10 ^ 10) + 2 / 10 ^ 8 := by
  let k := Nat.log 2 ⌊x⌋₊
  have hx0 := lt_of_lt_of_le zero_lt_one hx
  have hl : 1 ≤ x / (2 : ℚ) ^ k := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have h : (2 : ℕ) ^ k ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hx).ne'
    exact_mod_cast (Nat.le_floor_iff hx0.le).mp h
  have hu : x / (2 : ℚ) ^ k ≤ 2 := by
    rw [div_le_iff₀ (by positivity), mul_comm, ← pow_succ]
    have h := Nat.lt_of_floor_lt (a := x) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊)
    exact_mod_cast h.le
  have h := residual_le _ hl hu
  rw [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Real.log_div (by positivity) (by positivity),
    Real.log_pow] at h
  have h2 : (6931471808 : ℝ) / 10000000000 ≤ Real.log 2 + 5 / 10 ^ 10 :=
    by linarith only [Real.log_two_gt_d9]
  unfold logBound
  dsimp only
  push_cast
  linarith only [h, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)]

end FormalSLT.Applications.SharpLog
