/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.IidBrierRiskCertificate

/-! # Risk of a convex combination of binary forecasts

For binary outcomes the errors in a row have the same sign. Their pairwise products lie
in [0,1], and their weighted sum is exactly the Brier loss of the pooled probability.
Controlling all pairs on one event allows the weights to depend on the sample. -/

namespace FormalSLT.Applications.EnsembleBrierRisk

open MeasureTheory FormalSLT.Statistics FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
open FormalSLT.Applications.IidBrierRiskCertificate

variable {K : ℕ}

abbrev PairBins := List (ℕ × ℕ)

/-- Each bin stores the product of two absolute errors in integer units and its multiplicity. -/
def moment (p : ℕ) (bins : PairBins) : ℕ := (bins.map fun b ↦ b.2 * b.1 ^ p).sum

def Valid (n scale : ℕ) (bins : PairBins) : Prop :=
  0 < scale ∧ moment 0 bins = n ∧ bins.all (fun b ↦ b.1 ≤ scale ^ 2 && 0 < b.2) = true

instance (n scale : ℕ) (bins : PairBins) : Decidable (Valid n scale bins) := by
  unfold Valid
  infer_instance

noncomputable section

def pairLoss (ij : Fin K × Fin K) (z : Observation K) : ℝ :=
  ((z.2 ij.1 : ℝ) - (if z.1 then 1 else 0)) * ((z.2 ij.2 : ℝ) - (if z.1 then 1 else 0))

def blendLoss (w : Fin K → ℝ) (z : Observation K) : ℝ :=
  ((∑ i, w i * (z.2 i : ℝ)) - (if z.1 then 1 else 0)) ^ 2

def combine (w : Fin K → ℝ) (u : Fin K → Fin K → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * u i j

theorem pair_measurable (ij : Fin K × Fin K) : Measurable (pairLoss ij) := by
  have hy : Measurable (fun y : Bool ↦ if y then (1 : ℝ) else 0) := Measurable.of_discrete
  exact (((measurable_subtype_coe.comp ((measurable_pi_apply ij.1).comp measurable_snd)).sub
    (hy.comp measurable_fst))).mul
    ((measurable_subtype_coe.comp ((measurable_pi_apply ij.2).comp measurable_snd)).sub
      (hy.comp measurable_fst))

theorem pair_mem (ij : Fin K × Fin K) (z : Observation K) : pairLoss ij z ∈ Set.Icc 0 1 := by
  obtain ⟨y, q⟩ := z
  have hi := (q ij.1).property
  have hj := (q ij.2).property
  cases y <;> simp only [pairLoss, Bool.false_eq_true, if_false, if_true, sub_zero]
  · exact ⟨mul_nonneg hi.1 hj.1, mul_le_one₀ hi.2 hj.1 hj.2⟩
  · rw [← neg_mul_neg, neg_sub, neg_sub]
    exact ⟨mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hj.2),
      mul_le_one₀ (sub_le_self _ hi.1) (sub_nonneg.mpr hj.2) (sub_le_self _ hj.1)⟩

theorem blend_eq_pairs {w : Fin K → ℝ} (hw : IsPMF w) (z : Observation K) :
    blendLoss w z = combine w (fun i j ↦ pairLoss (i, j) z) := by
  let y : ℝ := if z.1 then 1 else 0
  have h : (∑ i, w i * (z.2 i : ℝ)) - y = ∑ i, w i * ((z.2 i : ℝ) - y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_one, one_mul]
  change ((∑ i, w i * (z.2 i : ℝ)) - y) ^ 2 = _
  rw [h, sq, Finset.sum_mul]
  unfold combine
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold pairLoss y
  ring

theorem blend_risk_le (μ : Measure (Observation K)) [IsProbabilityMeasure μ]
    {w : Fin K → ℝ} (hw : IsPMF w) {u : Fin K → Fin K → ℝ}
    (hu : ∀ i j, (∫ z, pairLoss (i, j) z ∂μ) ≤ u i j) :
    (∫ z, blendLoss w z ∂μ) ≤ combine w u := by
  have hi (i j : Fin K) : Integrable (fun z ↦ w i * w j * pairLoss (i, j) z) μ :=
    (Integrable.of_mem_Icc 0 1 (pair_measurable (i, j)).aemeasurable
      (Filter.Eventually.of_forall (pair_mem (i, j)))).const_mul _
  simp_rw [blend_eq_pairs hw, combine]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j)]
  apply Finset.sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ ↦ hi i j)]
  apply Finset.sum_le_sum
  intro j _
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hu i j) (mul_nonneg (hw.nonneg i) (hw.nonneg j))

def values (scale : ℕ) (bins : PairBins) : List ℝ :=
  bins.flatMap fun b ↦ List.replicate b.2 ((b.1 : ℝ) / scale ^ 2)

def Matches {n : ℕ} (x : Fin n → Observation K) (scale : ℕ)
    (table : Fin K → Fin K → PairBins) : Prop :=
  ∀ i j, (List.ofFn fun a ↦ pairLoss (i, j) (x a)).Perm (values scale (table i j))

theorem sum_pair_powers (scale p : ℕ) (bins : PairBins) :
    ((values scale bins).map (· ^ p)).sum = (moment p bins : ℝ) / (scale : ℝ) ^ (2 * p) := by
  induction bins with
  | nil => simp [values, moment]
  | cons b tail ih =>
    simp only [values, List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    rw [ih]
    simp only [moment, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, add_div, ← pow_mul, div_pow]
    ring

theorem statistics {n scale : ℕ} {v : Fin n → ℝ} {bins : PairBins} (hn : 0 < n)
    (h : (List.ofFn v).Perm (values scale bins)) :
    sampleMean v = columnMean n scale (moment 1 bins) ∧
    sampleVarianceBessel v = columnVariance n scale (moment 1 bins) (moment 2 bins) := by
  have hs (p : ℕ) : ∑ j, v j ^ p = (moment p bins : ℝ) / (scale : ℝ) ^ (2 * p) := by
    have hh := (h.map (fun a ↦ a ^ p)).sum_eq
    rw [sum_pair_powers] at hh
    simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hh
  have hm : sampleMean v = columnMean n scale (moment 1 bins) := by
    simpa [sampleMean, columnMean] using congrArg (fun r : ℝ ↦ r / n) (hs 1)
  refine ⟨hm, ?_⟩
  rw [sampleVarianceBessel_eq_centered_secondMoment_sub_meanSq hn v 0]
  simp only [sub_zero, hs 2, hm, columnVariance]

def PairBound (K n scale : ℕ) (bins : PairBins) (δ cap : ℝ) : Prop :=
  let m := columnMean n scale (moment 1 bins)
  let v := columnVariance n scale (moment 1 bins) (moment 2 bins)
  let L := penalty (K * K) n δ
  m + 5 / 2 * Real.sqrt (v * L / n) + 5 * L / n ≤ cap

/-- A single exceptional set covers every convex blend, including weights chosen after
inspecting the paired losses, at every prefix of length at least two. -/
theorem anytime_blend_event [NeZero K] (μ : Measure (Observation K)) [IsProbabilityMeasure μ]
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ E : Set (ℕ → Observation K), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, 2 ≤ n → ∀ scale table,
        Matches (fun a : Fin n ↦ x a) scale table →
        ∀ u, (∀ i j, PairBound K n scale (table i j) δ (u i j)) →
        ∀ w, IsPMF w → (∫ z, blendLoss w z ∂μ) ≤ combine w u := by
  obtain ⟨E, hm, hp, hg⟩ := exists_uniformSelectedHypothesisEmpiricalBernstein_event μ
    pairLoss pair_measurable pair_mem hd hd'
  refine ⟨E, hm, hp, ?_⟩
  intro x hx n hn scale table ht u hu w hw
  refine blend_risk_le μ hw fun i j ↦ ?_
  obtain ⟨ha, hv⟩ := statistics (by omega : 0 < n) (ht i j)
  have h := hg x hx n hn (i, j)
  simp only [FormalSLT.PACBayes.InfiniteProductMeasureBridge.natSamplePrefix,
    Fintype.card_prod, Fintype.card_fin, ha, hv] at h
  exact h.le.trans (hu i j)

/-- The same cross moments give the observed Brier score of the actual blend. -/
theorem blend_sample_mean {n scale : ℕ} (hn : 0 < n) {x : Fin n → Observation K}
    {table : Fin K → Fin K → PairBins} (ht : Matches x scale table)
    {w : Fin K → ℝ} (hw : IsPMF w) :
    sampleMean (fun a ↦ blendLoss w (x a)) =
      combine w (fun i j ↦ columnMean n scale (moment 1 (table i j))) := by
  have he (i j : Fin K) := (statistics hn (ht i j)).1
  simp_rw [blend_eq_pairs hw, combine, ← he, sampleMean]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_div]
  simp_rw [← Finset.mul_sum, mul_div_assoc]

/-- At one prespecified horizon the union over ordered pairs protects every blend. -/
theorem fixed_blend_event [NeZero K] {n : ℕ} (hn : 0 < n)
    (μ : Measure (Observation K)) [IsProbabilityMeasure μ] {δ t : ℝ}
    (hd : 0 < δ) (ht : 0 ≤ t) (hw : Real.log (2 * (K * K : ℕ) / δ) ≤ 2 * n * t ^ 2) :
    ∃ E : Set (Fin n → Observation K), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ scale table, Matches x scale table → ∀ w, IsPMF w →
        (∫ z, blendLoss w z ∂μ) ≤
          combine w (fun i j ↦ columnMean n scale (moment 1 (table i j))) + t := by
  obtain ⟨E, hm, hp, hg⟩ := fixedClass_event hn μ pairLoss pair_measurable pair_mem hd ht
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hw)
  refine ⟨E, hm, hp, ?_⟩
  intro x hx scale table hm w hpmf
  let m := fun i j ↦ columnMean n scale (moment 1 (table i j))
  have hu (i j : Fin K) : (∫ z, pairLoss (i, j) z ∂μ) ≤ m i j + t := by
    have h := hg x hx (i, j)
    rw [(statistics hn (hm i j)).1] at h
    exact h
  apply (blend_risk_le μ hpmf hu).trans
  apply le_of_eq
  simp [combine, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    hpmf.sum_one, m]

/-- A certificate of optimality for the two-model upper bound. The first two
cases cover endpoint minima. The last case checks the vertex of a convex quadratic. -/
theorem optimal_two {w : Fin 2 → ℝ} (hw : IsPMF w) {u : Fin 2 → Fin 2 → ℝ}
    (hsym : u 0 1 = u 1 0)
    (h : (w 0 = 1 ∧ u 0 0 ≤ u 1 1 ∧ u 0 0 ≤ u 0 1) ∨
         (w 0 = 0 ∧ u 1 1 ≤ u 0 0 ∧ u 1 1 ≤ u 0 1) ∨
         (0 ≤ u 0 0 - 2 * u 0 1 + u 1 1 ∧
           (u 0 0 - 2 * u 0 1 + u 1 1) * w 0 = u 1 1 - u 0 1)) :
    ∀ v, IsPMF v → combine w u ≤ combine v u := by
  intro v hv
  have hs {p : Fin 2 → ℝ} (hp : IsPMF p) : p 1 = 1 - p 0 := by
    have he := hp.sum_one
    rw [Fin.sum_univ_two] at he
    linarith
  have h0 := hv.nonneg 0
  have h1 := hv.nonneg 1
  rw [hs hv] at h1
  simp only [combine, Fin.sum_univ_two, hs hw, hs hv, ← hsym]
  rcases h with ⟨hw0, hab, hac⟩ | ⟨hw0, hba, hbc⟩ | ⟨hc, he⟩
  · rw [hw0]
    linarith [mul_nonneg (sq_nonneg (1 - v 0)) (sub_nonneg.mpr hab),
      mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hac)]
  · rw [hw0]
    linarith [mul_nonneg (sq_nonneg (v 0)) (sub_nonneg.mpr hba),
      mul_nonneg (mul_nonneg h0 h1) (sub_nonneg.mpr hbc)]
  · linarith [mul_nonneg hc (sq_nonneg (v 0 - w 0)), congrArg (· * (v 0 - w 0)) he]

end
end FormalSLT.Applications.EnsembleBrierRisk
