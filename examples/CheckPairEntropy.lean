import FormalSLT.PACBayes.PairEntropy

open FormalSLT.PACBayes.PairEntropy

#check @entropy_le
#print axioms entropy_le

-- A larger coefficient already fails for two equally likely atoms.
example {c : ℝ} (h : ∀ w : Fin 2 → ℝ, FormalSLT.PACBayesKL.IsPMF w →
    2 * (∑ i, w i * Real.log (w i)) ≤ -c * (1 - ∑ i, w i ^ 2)) :
    c ≤ Real.log 16 := by
  have hw : FormalSLT.PACBayesKL.IsPMF (fun _ : Fin 2 ↦ (1 : ℝ) / 2) := by
    constructor
    · intro i
      norm_num
    · norm_num [Fin.sum_univ_two]
  have bound := h _ hw
  simp only [Fin.sum_univ_two, one_div, Real.log_inv] at bound
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
  norm_num
  linarith
