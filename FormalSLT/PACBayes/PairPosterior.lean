/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.PACBayes.PairEntropy

/-! # A diagonal prior for the posterior of two independent draws

A blend with weights `w` induces the ordered pair posterior `w ⊗ w`. Assigning
sixteen times as much prior mass to diagonal entries as to other entries lowers
the worst-case KL penalty for this family. A point mass attains the bound.
The prior is fixed independently of the data and the weights.
-/

namespace FormalSLT.PACBayes.PairPosterior

open FormalSLT.PACBayesKL

noncomputable section

variable {K : ℕ}

/-- Ordered pair law from two independent draws with common weights. -/
def product (w : Fin K → ℝ) (p : Fin K × Fin K) : ℝ := w p.1 * w p.2

theorem product_pmf {w : Fin K → ℝ} (hw : IsPMF w) : IsPMF (product w) := by
  refine ⟨fun p ↦ mul_nonneg (hw.nonneg p.1) (hw.nonneg p.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp [product, ← Finset.mul_sum, hw.sum_one]

/-- Diagonal mass is sixteen times the mass of each off-diagonal entry. -/
def prior (K : ℕ) (p : Fin K × Fin K) : ℝ :=
  (if p.1 = p.2 then 16 else 1) / ((K * (K + 15) : ℕ) : ℝ)

theorem prior_full (K : ℕ) [NeZero K] : IsFullSupportPMF (prior K) := by
  have hk := NeZero.pos K
  have hd : 0 < ((K * (K + 15) : ℕ) : ℝ) := by positivity
  have hp (p : Fin K × Fin K) : 0 < prior K p :=
    div_pos (by split <;> norm_num) hd
  refine ⟨⟨fun p ↦ (hp p).le, ?_⟩, hp⟩
  unfold prior
  rw [← Finset.sum_div, div_eq_iff hd.ne', one_mul, Fintype.sum_prod_type]
  have he (i j : Fin K) : (if i = j then (16 : ℝ) else 1) = 1 + (if i = j then 15 else 0) := by
    split <;> norm_num
  simp [he, Finset.sum_add_distrib, mul_add]

private theorem entry_eq [NeZero K] (w : Fin K → ℝ) (i j : Fin K) :
    w i * w j * Real.log (w i * w j / prior K (i, j)) =
      w i * w j * Real.log ((K * (K + 15) : ℕ) : ℝ) +
      (w i * Real.log (w i)) * w j + w i * (w j * Real.log (w j)) -
      (if i = j then w i ^ 2 * Real.log 16 else 0) := by
  have hk := NeZero.pos K
  have hd : ((K * (K + 15) : ℕ) : ℝ) ≠ 0 := by positivity
  have hprod : w i * w j * Real.log (w i * w j / prior K (i, j)) =
      w i * w j * (Real.log (w i) + Real.log (w j) - Real.log (prior K (i, j))) := by
    by_cases hi : w i = 0
    · simp [hi]
    by_cases hj : w j = 0
    · simp [hj]
    rw [Real.log_div (mul_ne_zero hi hj) ((prior_full K).pos _).ne', Real.log_mul hi hj]
  rw [hprod]
  by_cases he : i = j
  · subst j
    simp only [prior, if_true, Real.log_div (by norm_num : (16 : ℝ) ≠ 0) hd]
    ring
  · simp only [prior, if_neg he, Real.log_div one_ne_zero hd, Real.log_one]
    ring

/-- Exact KL decomposition, valid also when some weights vanish. -/
theorem kl_eq [NeZero K] {w : Fin K → ℝ} (hw : IsPMF w) :
    klDiv (product w) (prior K) = Real.log ((K * (K + 15) : ℕ) : ℝ) +
      2 * (∑ i, w i * Real.log (w i)) - (∑ i, w i ^ 2) * Real.log 16 := by
  rw [klDiv, Fintype.sum_prod_type]
  simp only [product, entry_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [← Finset.sum_mul, ← Finset.mul_sum, hw.sum_one]
  ring

/-- A single complexity bound for every product posterior. The two log-weight
terms pay for the lower off-diagonal prior mass. -/
theorem kl_le [NeZero K] {w : Fin K → ℝ} (hw : IsPMF w) :
    klDiv (product w) (prior K) ≤ Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) := by
  have hk := NeZero.pos K
  rw [kl_eq hw, Real.log_div (by positivity) (by norm_num)]
  linarith only [PairEntropy.entropy_le hw]

end

end FormalSLT.PACBayes.PairPosterior
