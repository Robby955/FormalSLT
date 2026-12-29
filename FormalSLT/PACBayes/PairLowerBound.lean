/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.PACBayes.PairPosterior

/-! # Minimax constant KL penalty for product weights

For two to seventeen models, no full-support prior improves on the diagonal
prior's KL ceiling over all product posteriors. It suffices to test point masses
and equal blends of two atoms. All these posteriors attain the ceiling against
the diagonal prior, which is itself a mixture of them.

This concerns a constant KL ceiling, independent of weights. It imposes no
lower bound on other risk methods or on a weight-dependent KL penalty.
-/

namespace FormalSLT.PACBayes.PairLowerBound

open FormalSLT.PACBayesKL FormalSLT.PACBayes.PairPosterior

variable {K : ℕ} {π : Fin K × Fin K → ℝ}

/-- An equal blend, reducing to a point mass when the indices coincide. -/
private noncomputable def half (i j k : Fin K) : ℝ :=
  ((if k = i then 1 else 0) + (if k = j then 1 else 0)) / 2

private theorem half_pmf (i j : Fin K) : IsPMF (half i j) := by
  constructor
  · intro k
    unfold half
    split_ifs <;> norm_num
  · norm_num [half, ← Finset.sum_div, Finset.sum_add_distrib]

private theorem half_sum (i j : Fin K) (f : Fin K → ℝ) :
    ∑ k, half i j k * f k = (f i + f j) / 2 := by
  simp [half, div_mul_eq_mul_div, add_mul, ← Finset.sum_div, Finset.sum_add_distrib]

private theorem half_tight [NeZero K] (i j : Fin K) :
    klDiv (product (half i j)) (prior K) = Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) := by
  have hk := NeZero.pos K
  rw [kl_eq (half_pmf i j), Real.log_div (by positivity) (by norm_num)]
  simp_rw [sq, half_sum]
  by_cases h : i = j
  · subst j
    norm_num [half]
  · have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      norm_num
    simp [half, h, Ne.symm h, one_div, Real.log_inv, h16]
    ring

/-- Relative to the diagonal prior, changing the prior adds a posterior
average of the log ratio. The identity also holds at zero posterior masses. -/
private theorem change_prior [NeZero K] (hπ : IsFullSupportPMF π) (ρ : Fin K × Fin K → ℝ) :
    klDiv ρ π = klDiv ρ (prior K) +
      ∑ p, ρ p * Real.log (prior K p / π p) := by
  rw [klDiv, klDiv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : ρ p = 0
  · simp [h]
  rw [Real.log_div h (hπ.pos p).ne', Real.log_div h ((prior_full K).pos p).ne',
    Real.log_div ((prior_full K).pos p).ne' (hπ.pos p).ne']
  ring

/-- The diagonal prior is a mixture of equal blends. Before normalizing by
`K(K+15)`, each distinct ordered pair gets mass 2 and each singleton gets
mass `17-K`, explaining the restriction on the number of models. -/
private theorem mixture_neg (hk : 2 ≤ K) (hu : K ≤ 17) (f : Fin K × Fin K → ℝ)
    (h : ∀ i j, f (i, i) + f (i, j) + f (j, i) + f (j, j) < 0) :
    ∑ p, prior K p * f p < 0 := by
  have hd : ∑ i, f (i, i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ by linarith only [h i i]
  have hp : (∑ p : Fin K × Fin K,
      (f (p.1, p.1) + f p + f (p.2, p.1) + f (p.2, p.2))) <
      ∑ p : Fin K × Fin K, if p.1 = p.2 then 4 * f (p.1, p.1) else 0 := by
    refine Finset.sum_lt_sum (fun ⟨i, j⟩ _ ↦ ?_) ?_
    · by_cases e : i = j
      · subst j
        simp
        linarith
      · exact (h i j).le.trans_eq (if_neg e).symm
    · let i : Fin K := ⟨0, by omega⟩
      let j : Fin K := ⟨1, by omega⟩
      refine ⟨(i, j), Finset.mem_univ _, ?_⟩
      exact (h i j).trans_eq (if_neg (by simp [i, j])).symm
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum] at hp
  rw [Finset.sum_comm (f := fun i j ↦ f (j, i))] at hp
  have he (p : Fin K × Fin K) : prior K p * f p =
      (f p + (if p.1 = p.2 then 15 * f p else 0)) / ((K * (K + 15) : ℕ) : ℝ) := by
    unfold prior
    split <;> ring
  simp_rw [he]
  rw [← Finset.sum_div]
  have hk' : 0 < K := by omega
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  simp [Fintype.sum_prod_type, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hu' : (K : ℝ) ≤ 17 := by exact_mod_cast hu
  linarith only [hp, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') hd]

/-- For every full-support prior, some product posterior incurs at least
the diagonal prior's worst-case KL penalty. -/
theorem exists_product_kl_ge (hk : 2 ≤ K) (hu : K ≤ 17) (hπ : IsFullSupportPMF π) :
    ∃ w : Fin K → ℝ, IsPMF w ∧
      Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) ≤ klDiv (product w) π := by
  letI : NeZero K := ⟨by omega⟩
  by_contra! h
  let f (p : Fin K × Fin K) := Real.log (prior K p / π p)
  refine (klDiv_nonneg (prior_full K).toIsPMF hπ).not_gt (mixture_neg hk hu f ?_)
  intro i j
  have hl := h (half i j) (half_pmf i j)
  rw [change_prior hπ, half_tight, add_lt_iff_neg_left, Fintype.sum_prod_type] at hl
  change (∑ k, ∑ l, half i j k * half i j l * f (k, l)) < 0 at hl
  simp_rw [mul_assoc, ← Finset.mul_sum, half_sum] at hl
  linarith only [hl]

/-- For two through seventeen models the displayed constant is attainable
and is no larger than any full-support prior's uniform KL ceiling. -/
theorem minimax (K : ℕ) (hk : 2 ≤ K) (hu : K ≤ 17) :
    IsFullSupportPMF (prior K) ∧
    (∀ w : Fin K → ℝ, IsPMF w →
      klDiv (product w) (prior K) ≤ Real.log (((K * (K + 15) : ℕ) : ℝ) / 16)) ∧
    ∀ π : Fin K × Fin K → ℝ, IsFullSupportPMF π →
      ∃ w : Fin K → ℝ, IsPMF w ∧
        Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) ≤ klDiv (product w) π := by
  letI : NeZero K := ⟨by omega⟩
  exact ⟨prior_full K, fun _ hw ↦ kl_le hw, fun _ hπ ↦ exists_product_kl_ge hk hu hπ⟩

end FormalSLT.PACBayes.PairLowerBound
