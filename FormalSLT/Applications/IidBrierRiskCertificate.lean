/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.CompactHalfTiltBrierCertificate
import FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-! # Empirical-Bernstein risk certificates for binary forecasts on iid observations

A column records the multiplicities of observed (outcome, forecast) pairs. The order within
a prefix is immaterial to its mean and variance. One event covers all prefixes and all
models in the prespecified catalog. -/

namespace FormalSLT.Applications.IidBrierRiskCertificate

open MeasureTheory FormalSLT.Statistics FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
open FormalSLT.PACBayes.InfiniteEmpiricalBernsteinStitch
open scoped BigOperators unitInterval

structure Bin where
  outcome : Bool
  forecast : ℕ
  count : ℕ

def Bin.errorUnits (scale : ℕ) (b : Bin) : ℕ :=
  if b.outcome then scale - b.forecast else b.forecast

/-- Numerator of the sum of the p-th powers of the observed Brier losses. -/
def moment (scale p : ℕ) (bins : List Bin) : ℕ :=
  (bins.map fun b ↦ b.count * b.errorUnits scale ^ (2 * p)).sum

noncomputable section

def losses (scale : ℕ) (bins : List Bin) : List ℝ :=
  bins.flatMap fun b ↦ List.replicate b.count (((b.errorUnits scale : ℝ) / scale) ^ 2)

theorem sum_pow_losses (scale p : ℕ) (bins : List Bin) :
    ((losses scale bins).map (· ^ p)).sum =
      (moment scale p bins : ℝ) / (scale : ℝ) ^ (2 * p) := by
  induction bins with
  | nil => simp [losses, moment]
  | cons b tail ih =>
    simp only [losses, List.flatMap_cons, List.map_append, List.map_replicate,
      List.sum_append, List.sum_replicate, nsmul_eq_mul] at ih ⊢
    rw [ih]
    simp only [moment, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, add_div, ← pow_mul, div_pow]
    ring

theorem sum_pow_of_match {n scale : ℕ} {v : Fin n → ℝ} {bins : List Bin}
    (h : (List.ofFn v).Perm (losses scale bins)) (p : ℕ) :
    ∑ j, v j ^ p = (moment scale p bins : ℝ) / (scale : ℝ) ^ (2 * p) := by
  have hsum := (h.map (fun a ↦ a ^ p)).sum_eq
  rw [sum_pow_losses] at hsum
  simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hsum

def columnMean (n scale first : ℕ) : ℝ := (first : ℝ) / (scale : ℝ) ^ 2 / n

def columnVariance (n scale first second : ℕ) : ℝ :=
  ((second : ℝ) / (scale : ℝ) ^ 4 - n * columnMean n scale first ^ 2) / (n - 1 : ℝ)

theorem mean_of_match {n scale : ℕ} {v : Fin n → ℝ} {bins : List Bin}
    (h : (List.ofFn v).Perm (losses scale bins)) :
    sampleMean v = columnMean n scale (moment scale 1 bins) := by
  have hs := sum_pow_of_match h 1
  simp only [pow_one, Nat.mul_one] at hs
  simp only [sampleMean, columnMean, hs]

theorem variance_of_match {n scale : ℕ} {v : Fin n → ℝ} {bins : List Bin}
    (hn : 0 < n) (h : (List.ofFn v).Perm (losses scale bins)) :
    sampleVarianceBessel v = columnVariance n scale (moment scale 1 bins) (moment scale 2 bins) := by
  rw [sampleVarianceBessel_eq_centered_secondMoment_sub_meanSq hn v 0]
  simp only [sub_zero, sum_pow_of_match h 2, mean_of_match h, columnVariance]

abbrev Observation (K : ℕ) := Bool × (Fin K → I)

def brier {K : ℕ} (i : Fin K) (z : Observation K) : ℝ :=
  ((z.2 i : ℝ) - (if z.1 then 1 else 0)) ^ 2

@[fun_prop] theorem brier_measurable {K : ℕ} (i : Fin K) : Measurable (brier i) := by
  have hy : Measurable (fun y : Bool ↦ if y then (1 : ℝ) else 0) := Measurable.of_discrete
  exact ((measurable_subtype_coe.comp ((measurable_pi_apply i).comp measurable_snd)).sub
    (hy.comp measurable_fst)).pow_const 2

theorem brier_mem_Icc {K : ℕ} (i : Fin K) (z : Observation K) : brier i z ∈ Set.Icc 0 1 := by
  obtain ⟨y, q⟩ := z
  have h := (q i).property
  cases y <;> simp only [brier, Bool.false_eq_true, if_false, if_true, sub_zero]
    <;> exact ⟨sq_nonneg _, by nlinarith [h.1, h.2, mul_nonneg h.1 (sub_nonneg.mpr h.2)]⟩

/-- A rational logarithm ceiling and a rational square-root witness yield an upper endpoint. -/
theorem endpoint_le {n : ℕ} {m v L U s cap : ℝ} (hn : 0 < n) (hv : 0 ≤ v)
    (hL : L ≤ U) (hs : 0 ≤ s) (hsq : v * U / n ≤ s ^ 2)
    (hcap : m + 5 / 2 * s + 5 * U / n ≤ cap) :
    m + 5 / 2 * Real.sqrt (v * L / n) + 5 * L / n ≤ cap := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : v * L / n ≤ s ^ 2 := (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL hv) hn'.le).trans hsq
  have hroot := (Real.sqrt_le_left hs).mpr ha
  exact le_trans (by gcongr) hcap

/-- Simultaneous Hoeffding bound for a finite family of measurable unit-interval losses
on a fixed number of iid draws. The selected index can depend on the sample. -/
theorem fixedClass_event {ι Z : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Z]
    {n : ℕ} (hn : 0 < n) (μ : Measure Z) [IsProbabilityMeasure μ]
    (loss : ι → Z → ℝ) (hm : ∀ i, Measurable (loss i)) (hb : ∀ i z, loss i z ∈ Set.Icc 0 1)
    {δ t : ℝ} (hd : 0 < δ) (ht : 0 ≤ t)
    (hw : Real.log (2 * Fintype.card ι / δ) ≤ 2 * n * t ^ 2) :
    ∃ E : Set (Fin n → Z), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ i, (∫ z, loss i z ∂μ) ≤ sampleMean (fun j ↦ loss i (x j)) + t := by
  let P := Measure.pi (fun _ : Fin n ↦ μ)
  let risk := fun i ↦ ∫ z, loss i z ∂μ
  let avg := fun (i : ι) (x : Fin n → Z) ↦ sampleMean (fun j ↦ loss i (x j))
  let bad := fun i ↦ {x | t ≤ |avg i x - risk i|}
  have havg (i : ι) : Measurable (avg i) := by
    unfold avg sampleMean
    fun_prop
  have hmean (i : ι) : ∫ x, avg i x ∂P = risk i := by
    have hi : Integrable (loss i) μ :=
      Integrable.of_mem_Icc 0 1 (hm i).aemeasurable
        (Filter.Eventually.of_forall (hb i))
    simp only [avg, sampleMean, integral_div]
    have hi' (j : Fin n) : Integrable (fun x : Fin n → Z ↦ loss i (x j)) P :=
      Integrable.of_mem_Icc 0 1
      ((hm i).comp (measurable_pi_apply j)).aemeasurable
      (Filter.Eventually.of_forall fun x ↦ hb i (x j))
    rw [integral_finsetSum Finset.univ (fun j _ ↦ hi' j)]
    have hcoord (j : Fin n) : (∫ x, loss i (x j) ∂P) = risk i := by
      have hmap : P.map (fun x ↦ x j) = μ := (measurePreserving_eval (fun _ : Fin n ↦ μ) j).map_eq
      unfold risk
      conv_rhs => rw [← hmap]
      apply (integral_map (measurable_pi_apply j).aemeasurable _).symm
      rw [hmap]
      exact hi.aestronglyMeasurable
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hK : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htail (i : ι) : P (bad i) ≤ ENNReal.ofReal (δ / Fintype.card ι) := by
    have hind := ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n ↦ μ)
      (X := fun _ : Fin n ↦ loss i) (fun _ ↦ (hm i).aemeasurable)
    have h := sampleMean_hoeffding_tail hn hind (by norm_num : (0 : ℝ) < 1)
      (fun j ↦ ((hm i).comp (measurable_pi_apply j)).aemeasurable)
      (fun j ↦ Filter.Eventually.of_forall fun x ↦ hb i (x j)) ht
    change P.real {x | t ≤ |avg i x - ∫ z, avg i z ∂P|} ≤ _ at h
    rw [hmean] at h
    simp only [sub_zero, one_pow, div_one] at h
    have he : Real.exp (-2 * n * t ^ 2) ≤ δ / (2 * Fintype.card ι) := by
      rw [show -2 * (n : ℝ) * t ^ 2 = -(2 * n * t ^ 2) by ring, Real.exp_neg,
        ← inv_div, inv_le_inv₀ (Real.exp_pos _) (by positivity)]
      exact (Real.log_le_iff_le_exp (by positivity)).mp hw
    rw [← ENNReal.ofReal_toReal (measure_ne_top P (bad i))]
    apply ENNReal.ofReal_le_ofReal
    exact h.trans (by linarith [show 2 * (δ / (2 * Fintype.card ι)) = δ / Fintype.card ι by field_simp])
  refine ⟨⋃ i, bad i, MeasurableSet.iUnion (fun i ↦
    measurableSet_le measurable_const ((havg i).sub measurable_const).abs), ?_, ?_⟩
  · calc
      P (⋃ i, bad i) ≤ ∑ i, P (bad i) := measure_iUnion_fintype_le P bad
      _ ≤ ∑ _i : ι, ENNReal.ofReal (δ / Fintype.card ι) := Finset.sum_le_sum fun i _ ↦ htail i
      _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp
  · intro x hx i
    have hout : x ∉ bad i := fun hh ↦ hx (Set.mem_iUnion.mpr ⟨i, hh⟩)
    have hlt : |avg i x - risk i| < t := lt_of_not_ge hout
    change risk i ≤ avg i x + t
    linarith [(abs_lt.mp hlt).1]

/-- Fixed-horizon Hoeffding comparison. The union over models makes the result valid for
data-selected mixture weights. The horizon n and radius t are fixed before sampling. -/
theorem fixedRisk_event {K n : ℕ} [NeZero K] (hn : 0 < n)
    (μ : Measure (Observation K)) [IsProbabilityMeasure μ]
    {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hw : Real.log (2 * K / δ) ≤ 2 * n * t ^ 2) :
    ∃ E : Set (Fin n → Observation K), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ ρ : Fin K → ℝ, IsPMF ρ →
        posteriorAverage ρ (fun i ↦ ∫ z, brier i z ∂μ) ≤
          posteriorAverage ρ (fun i ↦ sampleMean (fun j ↦ brier i (x j))) + t := by
  obtain ⟨E, hm, hp, hg⟩ := fixedClass_event hn μ brier brier_measurable brier_mem_Icc hδ ht
    (by simpa only [Fintype.card_fin] using hw)
  refine ⟨E, hm, hp, ?_⟩
  intro x hx ρ hρ
  calc
    _ ≤ ∑ i, ρ i * (sampleMean (fun j ↦ brier i (x j)) + t) := Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hg x hx i) (hρ.nonneg i)
    _ = _ := by simp [posteriorAverage, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      hρ.sum_one]

open FormalSLT.PACBayes.StabilityBridge
open FormalSLT.Applications.CompactHalfTiltBrierCertificate

/-- The stitched log penalty for a model chosen from K prespecified columns. -/
def penalty (K n : ℕ) (δ : ℝ) : ℝ :=
  Real.log K + Real.log ((Nat.log 2 n : ℝ) * ((Nat.log 2 n : ℝ) + 1) ^ 2 / δ)

theorem log_le_witness {a r u : ℝ} (k : ℕ) (hr : 0 < r)
    (ha : a = 2 ^ k * r) (hu : dyadicLogUpper k r ≤ u) : Real.log a ≤ u := by
  rw [ha]
  exact (log_two_pow_mul_le_dyadicLogUpper k hr).trans hu

/-- The numeric obligation recorded for a particular histogram and anytime endpoint. -/
def AnytimeBound (K n scale : ℕ) (bins : List Bin) (δ cap : ℝ) : Prop :=
  let m := columnMean n scale (moment scale 1 bins)
  let v := columnVariance n scale (moment scale 1 bins) (moment scale 2 bins)
  m + 5 / 2 * Real.sqrt (v * penalty K n δ / n) + 5 * penalty K n δ / n ≤ cap

/-- One event protects every matching numerical certificate, even after stopping or selection. -/
theorem anytime_event {K : ℕ} [NeZero K] (μ : Measure (Observation K)) [IsProbabilityMeasure μ]
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    ∃ E : Set (ℕ → Observation K), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, 2 ≤ n → ∀ (i : Fin K) scale bins cap,
        (List.ofFn (fun j : Fin n ↦ brier i (x j))).Perm (losses scale bins) →
        AnytimeBound K n scale bins δ cap → (∫ z, brier i z ∂μ) < cap := by
  obtain ⟨E, hm, hp, hg⟩ := exists_uniformSelectedHypothesisEmpiricalBernstein_event μ
    brier brier_measurable brier_mem_Icc hd hd'
  refine ⟨E, hm, hp, ?_⟩
  intro x hx n hn i scale bins cap hc hb
  apply lt_of_lt_of_le _ hb
  simpa only [FormalSLT.PACBayes.InfiniteProductMeasureBridge.natSamplePrefix,
    Fintype.card_fin, mean_of_match hc, variance_of_match (by omega : 0 < n) hc,
    penalty] using hg x hx n hn i

/-- A fixed-sample certificate uses a simultaneous two-sided Hoeffding interval. -/
def FixedBound (K n scale : ℕ) (bins : List Bin) (δ cap : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ Real.log (2 * K / δ) ≤ 2 * n * t ^ 2 ∧
    columnMean n scale (moment scale 1 bins) + t ≤ cap

/-- At one prespecified n, one event protects all matching fixed-sample certificates.
The deterministic radius depends only on the catalog, horizon, and confidence level. -/
theorem fixed_event {K n : ℕ} [NeZero K] (hn : 0 < n)
    (μ : Measure (Observation K)) [IsProbabilityMeasure μ] {δ : ℝ} (hd : 0 < δ) :
    ∃ E : Set (Fin n → Observation K), MeasurableSet E ∧
      Measure.pi (fun _ : Fin n ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ (i : Fin K) scale bins cap,
        (List.ofFn (fun j ↦ brier i (x j))).Perm (losses scale bins) →
        FixedBound K n scale bins δ cap → (∫ z, brier i z ∂μ) ≤ cap := by
  let t := Real.sqrt (Real.log (2 * K / δ) / (2 * n))
  have hn' : (0 : ℝ) < 2 * n := by positivity
  have hw : Real.log (2 * K / δ) ≤ 2 * n * t ^ 2 := by
    rw [mul_comm (2 * (n : ℝ)) (t ^ 2), ← div_le_iff₀ hn']
    unfold t
    rw [Real.sq_sqrt']
    exact le_max_left _ _
  obtain ⟨E, hm, hp, hg⟩ := fixedRisk_event hn μ hd (Real.sqrt_nonneg _) hw
  refine ⟨E, hm, hp, ?_⟩
  intro x hx i scale bins cap hc hb
  obtain ⟨s, hs, hsq, hcap⟩ := hb
  have hts : t ≤ s := (Real.sqrt_le_left hs).mpr ((div_le_iff₀ hn').mpr (by linarith))
  have h := hg x hx (diracPosterior i) (diracPosterior_isPMF i)
  simp only [posteriorAverage_diracPosterior, mean_of_match hc] at h
  linarith

end
end FormalSLT.Applications.IidBrierRiskCertificate
