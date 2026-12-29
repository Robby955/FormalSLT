import FormalSLT.PACBayesKL
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Entropy of product weights

The Shannon entropy of two independent draws is at least the probability
of different draws times `log 16`. Two equally weighted atoms attain equality.
-/

namespace FormalSLT.PACBayes.PairEntropy

open FormalSLT.PACBayesKL

/-- The quadratic through log at 1 and tangent at 1/2 majorizes log on (0,1].
The derivative of the difference changes sign at 1/2 and at 1/C. -/
private theorem log_quadratic {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    Real.log x ≤ (1 - x) * ((4 - 4 * Real.log 2) * x - 2) := by
  let C := 4 - 4 * Real.log 2
  have hC : 0 < C := by unfold C; linarith [Real.log_two_lt_d9]
  have hC' : C ≤ 2 := by unfold C; linarith [Real.log_two_gt_d9]
  let f (t : ℝ) := (1 - t) * (C * t - 2) - Real.log t
  let d (t : ℝ) := (2 * t - 1) * (1 - C * t) / t
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (d t) t := by
    have h := (((hasDerivAt_id' t).const_sub 1).mul
      (((hasDerivAt_id' t).const_mul C).sub_const 2)).sub (Real.hasDerivAt_log ht.ne')
    apply h.congr_deriv
    unfold d
    field_simp
    ring
  have diff {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ t ∈ Set.Ioo a b, f b - f a = d t * (b - a) := by
    obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d hab
      (fun y hy ↦ (hd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy ↦ hd y (ha.trans hy.1))
    exact ⟨t, ht, ((eq_div_iff (sub_pos.mpr hab).ne').mp he).symm⟩
  have half : f (1 / 2) = 0 := by
    simp only [f, C, one_div, Real.log_inv]
    ring
  have one : f 1 = 0 := by simp [f]
  apply sub_nonneg.mp
  change 0 ≤ f x
  rcases lt_trichotomy x (1 / 2) with h | rfl | h
  · obtain ⟨t, ht, he⟩ := diff hx h
    have ht0 := hx.trans ht.1
    have h1 : 2 * t - 1 ≤ 0 := by linarith [ht.2]
    have h2 : 0 ≤ 1 - C * t := by
      linarith [mul_le_mul_of_nonneg_right hC' ht0.le]
    have h3 : d t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h1 h2) ht0.le
    linarith [mul_nonpos_of_nonpos_of_nonneg h3 (sub_nonneg.mpr h.le)]
  · exact half.ge
  by_cases hc : C * x ≤ 1
  · obtain ⟨t, ht, he⟩ := diff (by norm_num) h
    have h1 : 0 ≤ 2 * t - 1 := by linarith [ht.1]
    have h2 : 0 ≤ 1 - C * t :=
      sub_nonneg.mpr ((mul_le_mul_of_nonneg_left ht.2.le hC.le).trans hc)
    have h3 : 0 ≤ d t := div_nonneg (mul_nonneg h1 h2) (by linarith)
    linarith [mul_nonneg h3 (sub_nonneg.mpr h.le)]
  rcases hx'.eq_or_lt with rfl | hlt
  · exact one.ge
  obtain ⟨t, ht, he⟩ := diff hx hlt
  have h1 : 0 ≤ 2 * t - 1 := by linarith [ht.1]
  have h2 : 1 - C * t ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_left ht.1.le hC.le]
  have h3 : d t ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h1 h2) (hx.trans ht.1).le
  linarith [mul_nonpos_of_nonpos_of_nonneg h3 (sub_nonneg.mpr hlt.le)]

variable {K : ℕ} {w : Fin K → ℝ}

/-- Symmetrize the cubic remainder. Each pair of distinct masses sums to at most one. -/
private theorem correction_nonpos (hw : IsPMF w) :
    ∑ i, w i * (1 - w i) * (w i - 1 / 2) ≤ 0 := by
  let f (i j : Fin K) := if i = j then 0 else w i * w j * (w i - 1 / 2)
  have row (i : Fin K) : ∑ j, f i j = w i * (1 - w i) * (w i - 1 / 2) := by
    have h : ∑ j ∈ Finset.univ.erase i, w j = 1 - w i := by
      linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i), hw.sum_one]
    rw [← Finset.add_sum_erase Finset.univ (f i) (Finset.mem_univ i),
      show f i i = 0 by simp [f], zero_add, ← h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ if_neg (Finset.mem_erase.mp hj).1.symm
  have pair (i j : Fin K) : f i j ≤ -f j i := by
    by_cases hij : i = j
    · simp [f, hij]
    have hij' : w i + w j ≤ 1 := by
      rw [← Finset.sum_pair hij, ← hw.sum_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hw.nonneg k
    simp only [f, if_neg hij, if_neg (Ne.symm hij)]
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hw.nonneg i) (hw.nonneg j))
      (sub_nonpos.mpr hij')]
  have h : ∑ i, ∑ j, f i j ≤ ∑ i, ∑ j, -f j i :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ pair i j
  simp only [Finset.sum_neg_distrib] at h
  rw [Finset.sum_comm (f := fun i j ↦ f j i)] at h
  simp_rw [row] at h
  linarith

/-- Sharp entropy lower bound in negative-entropy notation. The convention
`0 * log 0 = 0` allows arbitrary zero weights. -/
theorem entropy_le (hw : IsPMF w) :
    2 * (∑ i, w i * Real.log (w i)) ≤ -Real.log 16 * (1 - ∑ i, w i ^ 2) := by
  have h16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have point (i : Fin K) : 2 * (w i * Real.log (w i)) ≤
      -Real.log 16 * (w i - w i ^ 2) +
        (8 - 8 * Real.log 2) * (w i * (1 - w i) * (w i - 1 / 2)) := by
    rcases (hw.nonneg i).eq_or_lt with hi | hi
    · simp [← hi]
    have hi' : w i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hw.nonneg j) (Finset.mem_univ i)).trans_eq hw.sum_one
    rw [h16]
    linarith [mul_le_mul_of_nonneg_left (log_quadratic hi hi') hi.le]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ point i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hw.sum_one, ← Finset.mul_sum] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (by linarith [Real.log_two_lt_d9]) (correction_nonpos hw)))

end FormalSLT.PACBayes.PairEntropy
