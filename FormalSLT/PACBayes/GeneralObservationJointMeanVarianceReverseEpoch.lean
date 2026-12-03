/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationVarianceReverseEpoch
import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF
import FormalSLT.PACBayes.FiniteJointMeanVarianceReverse

/-!
# The joint reverse mean and Bessel-variance epoch under a general observation law

`FiniteJointMeanVarianceReverse` proves that the prefix sample mean is a
reverse martingale on the exchangeable filtration and combines it with the
reverse Bessel martingale into one joint score, for a finite observation type.
This module proves the same statements for iid observations from an arbitrary
probability measure and a measurable loss with values in `[0,1]`.

The joint score at reverse time `k` is

`t m (R - Rhat_k) - eta m Vhat_k - m log(1 + (e^t - 1 - t) Var)
  + e^(-t) kappa(m, eta) Var`,

where `R` and `Var` are the mean and variance of the loss under the observation
law and `Rhat_k`, `Vhat_k` are the sample mean and Bessel variance of the
prefix visible at reverse time `k`.  Its exponential is a nonnegative
submartingale, its endpoint expectation is at most one by
`jointMeanVarianceScore_expectation_le_one`, and Doob's inequality bounds the
probability that it crosses `1 / delta` anywhere in an epoch.

Everything here concerns one loss function.  Mixing over hypotheses and the
PAC-Bayes change of measure are separate steps.
-/

namespace FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverse

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.Concentration.SubGamma
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.FiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationVarianceMGF
open FormalSLT.PACBayes.GeneralObservationVarianceReverse
open FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF

noncomputable section

/-! ### From the scaled form of a maximal inequality to its confidence form -/

/-- If `ε * ν {ε ≤ f} ≤ 1` for every nonnegative threshold `ε`, then `f`
reaches `1 / delta` with probability at most `delta`. -/
theorem measure_inv_le_le_ofReal_of_forall_mul_le_one
    {α : Type*} [MeasurableSpace α] (ν : Measure α) (f : α → ℝ)
    (h : ∀ ε : ℝ≥0, ε * ν {x | (ε : ℝ) ≤ f x} ≤ 1)
    {delta : ℝ} (hdelta : 0 < delta) :
    ν {x | delta⁻¹ ≤ f x} ≤ ENNReal.ofReal delta := by
  let ε : ℝ≥0 := ⟨delta⁻¹, inv_nonneg.mpr hdelta.le⟩
  let d : ℝ≥0∞ := ENNReal.ofReal delta
  have hscaled := h ε
  have hεReal : (ε : ℝ) = delta⁻¹ := rfl
  have hε : (ε : ℝ≥0∞) = d⁻¹ := by
    calc
      (ε : ℝ≥0∞) = ENNReal.ofReal delta⁻¹ := by
        symm
        exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hdelta.le)
      _ = d⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hdelta]
  have hscaled' : d⁻¹ * ν {x | delta⁻¹ ≤ f x} ≤ 1 := by
    rw [hε] at hscaled
    rw [hεReal] at hscaled
    exact hscaled
  have hd0 : d ≠ 0 := by
    simpa [d] using (ENNReal.ofReal_ne_zero_iff.mpr hdelta)
  have hdtop : d ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    ν {x | delta⁻¹ ≤ f x} = d * (d⁻¹ * ν {x | delta⁻¹ ≤ f x}) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel hd0 hdtop, one_mul]
    _ ≤ d * 1 := mul_le_mul_right hscaled' d
    _ = ENNReal.ofReal delta := by simp [d]

variable {Z : Type*} [MeasurableSpace Z]

/-! ### Measurability and integrability of the prefix mean -/

/-- The sample mean of measurable losses is a measurable function of the
sample. -/
theorem measurable_sampleMean_comp {n : ℕ} {ell : Z → ℝ}
    (hell_meas : Measurable ell) :
    Measurable (fun x : Fin n → Z ↦ sampleMean (fun k ↦ ell (x k))) :=
  continuous_sampleMean.measurable.comp
    (measurable_pi_lambda _ fun k ↦ hell_meas.comp (measurable_pi_apply k))

/-- The prefix mean of a measurable loss is measurable on the horizon product
space. -/
theorem measurable_prefixSampleMean_ambient {N t : ℕ} (ht : t ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell) :
    Measurable (prefixSampleMean ht ell) := by
  have hcoord : Measurable
      (fun (x : Fin N → Z) (k : Fin t) ↦ ell (samplePrefix ht x k)) :=
    measurable_pi_lambda _ fun k ↦
      hell_meas.comp (measurable_pi_apply (Fin.castLE ht k))
  exact continuous_sampleMean.measurable.comp hcoord

/-- The prefix mean of a measurable loss is measurable for the exchangeable
reverse sigma algebra at the same prefix size. -/
theorem measurable_prefixSampleMean_of_measurable {N t : ℕ} (ht : t ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell) :
    Measurable[prefixExchangeableSpace (Z := Z) N t]
      (prefixSampleMean ht ell) := by
  intro s hs
  rw [measurableSet_prefixExchangeableSpace_iff]
  refine ⟨measurable_prefixSampleMean_ambient ht hell_meas hs, fun σ ↦ ?_⟩
  ext x
  simp only [Set.mem_preimage]
  rw [prefixSampleMean_samplePermutation ht ell x
    (σ : Equiv.Perm (Fin N)) σ.property]

omit [MeasurableSpace Z] in
/-- For a `[0,1]`-valued loss and a nonempty prefix, the prefix mean lies in
`[0,1]`. -/
theorem prefixSampleMean_mem_Icc_of_bounded {N t : ℕ} (ht_pos : 0 < t)
    (ht : t ≤ N) {ell : Z → ℝ} (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin N → Z) :
    prefixSampleMean ht ell x ∈ Set.Icc (0 : ℝ) 1 := by
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  unfold prefixSampleMean sampleMean
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun j _ ↦ (hell (samplePrefix ht x j)).1) htR.le
  · rw [div_le_iff₀ htR]
    calc
      (∑ j : Fin t, ell (samplePrefix ht x j)) ≤ ∑ _j : Fin t, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (hell (samplePrefix ht x j)).2
      _ = 1 * (t : ℝ) := by simp

/-- The prefix mean of a measurable `[0,1]`-valued loss is integrable under
every iid product law. -/
theorem integrable_prefixSampleMean_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu] {N t : ℕ} (ht_pos : 0 < t)
    (ht : t ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (prefixSampleMean ht ell)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  Integrable.of_bound
    (measurable_prefixSampleMean_ambient ht hell_meas).aestronglyMeasurable
    1
    (Eventually.of_forall fun x ↦ by
      have h := prefixSampleMean_mem_Icc_of_bounded ht_pos ht hell x
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

/-! ### The reverse conditional-expectation step for the mean -/

/-- Set-integral identity for one reverse conditional-expectation step of the
prefix mean under a general iid law. -/
theorem setIntegral_prefixSampleMean_succ_eq_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N n : ℕ} (hn : 0 < n) (h : n + 1 ≤ N) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {s : Set (Fin N → Z)}
    (hs : MeasurableSet[prefixExchangeableSpace (Z := Z) N (n + 1)] s) :
    ∫ x in s, prefixSampleMean h ell x
        ∂(Measure.pi (fun _ : Fin N ↦ mu)) =
      ∫ x in s, prefixSampleMean ((Nat.le_succ n).trans h) ell x
        ∂(Measure.pi (fun _ : Fin N ↦ mu)) := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  have hs' : MeasurableSet s :=
    (measurableSet_prefixExchangeableSpace_iff.mp hs).1
  have hinv (r : Fin (n + 1)) :
      samplePermutation (horizonDeletionPermutation h r) ⁻¹' s = s :=
    (measurableSet_prefixExchangeableSpace_iff.mp hs).2
      (horizonDeletionPrefixPermutation h r)
  have hint (r : Fin (n + 1)) :
      Integrable
        (fun x : Fin N → Z ↦
          prefixSampleMean ((Nat.le_succ n).trans h) ell
            (samplePermutation (horizonDeletionPermutation h r) x))
        (muN.restrict s) := by
    refine Integrable.of_bound
      ((measurable_prefixSampleMean_ambient
        ((Nat.le_succ n).trans h) hell_meas).comp
          (samplePermutation
            (horizonDeletionPermutation h r)).measurable).aestronglyMeasurable
      1 (Eventually.of_forall fun x ↦ ?_)
    have hb := prefixSampleMean_mem_Icc_of_bounded hn
      ((Nat.le_succ n).trans h) hell
      (samplePermutation (horizonDeletionPermutation h r) x)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  calc
    ∫ x in s, prefixSampleMean h ell x ∂muN =
        ∫ x in s,
          ((∑ r : Fin (n + 1),
              prefixSampleMean ((Nat.le_succ n).trans h) ell
                (samplePermutation (horizonDeletionPermutation h r) x)) /
            (n + 1 : ℝ)) ∂muN := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall
            (prefixSampleMean_eq_average_horizonDeletion hn h ell)
    _ = (∑ r : Fin (n + 1),
          ∫ x in s,
            prefixSampleMean ((Nat.le_succ n).trans h) ell
              (samplePermutation (horizonDeletionPermutation h r) x) ∂muN) /
          (n + 1 : ℝ) := by
            rw [integral_div]
            rw [integral_finsetSum Finset.univ (fun r _ ↦ hint r)]
    _ = (∑ _r : Fin (n + 1),
          ∫ x in s,
            prefixSampleMean ((Nat.le_succ n).trans h) ell x ∂muN) /
          (n + 1 : ℝ) := by
            apply congrArg (fun z : ℝ ↦ z / (n + 1 : ℝ))
            refine Finset.sum_congr rfl (fun r _ ↦ ?_)
            exact setIntegral_comp_samplePermutation_eq mu
              (horizonDeletionPermutation h r)
              (prefixSampleMean ((Nat.le_succ n).trans h) ell) hs' (hinv r)
    _ = ∫ x in s,
          prefixSampleMean ((Nat.le_succ n).trans h) ell x ∂muN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have hne : (n + 1 : ℝ) ≠ 0 := by positivity
            norm_num [Nat.cast_add]
            exact mul_div_cancel_left₀ _ hne

/-- **Reverse conditional-expectation step for the sample mean, general law.**
Under an iid product law, the mean of the first `n + 1` observations is the
conditional expectation of the mean of the first `n` observations given the
exchangeable prefix sigma algebra. -/
theorem prefixSampleMean_ae_eq_condExp_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N n : ℕ} (hn : 0 < n) (h : n + 1 ≤ N) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    prefixSampleMean h ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N (n + 1))
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixSampleMean ((Nat.le_succ n).trans h) ell) := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  haveI : IsProbabilityMeasure muN := by
    dsimp [muN]
    infer_instance
  have hsource : Integrable
      (prefixSampleMean ((Nat.le_succ n).trans h) ell) muN :=
    integrable_prefixSampleMean_of_measurable_bounded mu hn
      ((Nat.le_succ n).trans h) hell_meas hell
  have hcandidate : Integrable (prefixSampleMean h ell) muN :=
    integrable_prefixSampleMean_of_measurable_bounded mu
      (Nat.succ_pos n) h hell_meas hell
  have hm := prefixExchangeableSpace_le (Z := Z) N (n + 1)
  change prefixSampleMean h ell =ᵐ[muN]
    condExp (prefixExchangeableSpace (Z := Z) N (n + 1)) muN
      (prefixSampleMean ((Nat.le_succ n).trans h) ell)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hsource
    (fun _s _hs _hfinite ↦ hcandidate.integrableOn)
    (fun s hs _hfinite ↦ ?_)
    (measurable_prefixSampleMean_of_measurable h
      hell_meas).aestronglyMeasurable
  exact setIntegral_prefixSampleMean_succ_eq_of_measurable_bounded
    mu hn h hell_meas hell hs

/-! ### The reverse mean martingale -/

/-- The reverse mean process of a measurable loss is adapted to the
exchangeable reverse filtration. -/
theorem reverseMeanProcess_stronglyAdapted_of_measurable
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell) :
    StronglyAdapted (reverseBesselFiltration (Z := Z) N)
      (reverseMeanProcess N hN ell) := by
  intro k
  exact (measurable_prefixSampleMean_of_measurable
    (reverseBesselPrefixSize_le hN k) hell_meas).stronglyMeasurable

/-- The reverse mean process of a measurable `[0,1]`-valued loss is integrable
at every reverse time. -/
theorem reverseMeanProcess_integrable_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu] (N : ℕ) (hN : 2 ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Integrable (reverseMeanProcess N hN ell k)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  integrable_prefixSampleMean_of_measurable_bounded mu
    (lt_of_lt_of_le (by norm_num) (reverseBesselPrefixSize_two_le N k))
    (reverseBesselPrefixSize_le hN k) hell_meas hell

omit [MeasurableSpace Z] in
private theorem prefixSampleMean_eq_of_size_eq' {N t u : ℕ}
    (ht : t ≤ N) (hu : u ≤ N) (ell : Z → ℝ) (htu : t = u) :
    prefixSampleMean ht ell = prefixSampleMean hu ell := by
  subst u
  rfl

private theorem prefixSampleMean_ae_eq_condExp_of_succ_eq'
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N t u : ℕ} (hu_pos : 0 < u) (ht : t ≤ N) (hu : u ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (hsucc : u + 1 = t) :
    prefixSampleMean ht ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N t)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixSampleMean hu ell) := by
  subst t
  simpa only using
    (prefixSampleMean_ae_eq_condExp_of_measurable_bounded
      mu hu_pos ht hell_meas hell)

/-- One reverse step of the mean process is a conditional expectation under a
general iid law. -/
theorem reverseMeanProcess_ae_eq_condExp_succ_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    reverseMeanProcess N hN ell k =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (reverseBesselFiltration (Z := Z) N k)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (reverseMeanProcess N hN ell (k + 1)) := by
  let t := reverseBesselPrefixSize N k
  let u := reverseBesselPrefixSize N (k + 1)
  have hu_two : 2 ≤ u := reverseBesselPrefixSize_two_le N (k + 1)
  have htN : t ≤ N := reverseBesselPrefixSize_le hN k
  have huN : u ≤ N := reverseBesselPrefixSize_le hN (k + 1)
  have hut : u ≤ t := reverseBesselPrefixSize_antitone N (Nat.le_succ k)
  by_cases ht : t = 2
  · have hu : u = 2 := le_antisymm (ht ▸ hut) hu_two
    have hsame :
        reverseMeanProcess N hN ell (k + 1) =
          reverseMeanProcess N hN ell k := by
      have hsize : reverseBesselPrefixSize N (k + 1) =
          reverseBesselPrefixSize N k := hu.trans ht.symm
      unfold reverseMeanProcess
      exact prefixSampleMean_eq_of_size_eq' _ _ ell hsize
    rw [hsame]
    rw [condExp_of_stronglyMeasurable
      ((reverseBesselFiltration (Z := Z) N).le k)
      (reverseMeanProcess_stronglyAdapted_of_measurable N hN hell_meas k)
      (reverseMeanProcess_integrable_of_measurable_bounded
        mu N hN hell_meas hell k)]
  · have hsucc : u + 1 = t := by
      dsimp [t, u, reverseBesselPrefixSize] at *
      omega
    change prefixSampleMean htN ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N t)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixSampleMean huN ell)
    exact prefixSampleMean_ae_eq_condExp_of_succ_eq' mu
      (lt_of_lt_of_le (by norm_num) hu_two) htN huN hell_meas hell hsucc

/-- **Finite-horizon reverse mean martingale, general law.**  Under an iid
product law on an arbitrary measurable space, the prefix means of a measurable
`[0,1]`-valued loss at sizes `N, N - 1, ..., 2`, followed by a constant tail,
form a martingale in reverse sample-size time. -/
theorem reverseMeanProcess_martingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    Martingale (reverseMeanProcess N hN ell)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  martingale_nat
    (reverseMeanProcess_stronglyAdapted_of_measurable N hN hell_meas)
    (reverseMeanProcess_integrable_of_measurable_bounded
      mu N hN hell_meas hell)
    (reverseMeanProcess_ae_eq_condExp_succ_of_measurable_bounded
      mu N hN hell_meas hell)

/-! ### The joint reverse score -/

/-- Fixed-endpoint normalized joint mean and Bessel-variance score along
reverse prefix time, for one loss function under a general observation law.
For `2 ≤ m ≤ N`, at reverse time `N - m` it is `jointMeanVarianceScore` on the
first `m` observations. -/
def reverseJointMeanVarianceScore (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Z → ℝ) (t eta : ℝ) :
    ℕ → (Fin N → Z) → ℝ :=
  fun k x ↦
    t * (m : ℝ) * ((∫ z, ell z ∂mu) - reverseMeanProcess N hN ell k x) -
      eta * (m : ℝ) * reverseBesselProcess N hN ell k x -
      (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) +
      Real.exp (-t) * finiteJointMeanVarianceKappa m eta * variance ell mu

/-- Exponential transform of the joint reverse score. -/
def reverseJointMeanVarianceExponentialProcess (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Z → ℝ) (t eta : ℝ) :
    ℕ → (Fin N → Z) → ℝ :=
  fun k x ↦ Real.exp (reverseJointMeanVarianceScore N hN m mu ell t eta k x)

/-- The joint reverse score is unchanged by every horizon permutation supported
on the prefix visible at the current reverse time. -/
theorem reverseJointMeanVarianceScore_samplePermutation
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (mu : Measure Z) (ell : Z → ℝ)
    (t eta : ℝ) (k : ℕ) (x : Fin N → Z) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ j : Fin N, reverseBesselPrefixSize N k ≤ j.1 → σ j = j) :
    reverseJointMeanVarianceScore N hN m mu ell t eta k
        (samplePermutation σ x) =
      reverseJointMeanVarianceScore N hN m mu ell t eta k x := by
  unfold reverseJointMeanVarianceScore reverseMeanProcess reverseBesselProcess
  rw [prefixSampleMean_samplePermutation
      (reverseBesselPrefixSize_le hN k) ell x σ hσ,
    prefixBesselVariance_samplePermutation
      (reverseBesselPrefixSize_le hN k) ell x σ hσ]

/-- The exponential reverse score inherits prefix-permutation invariance. -/
theorem reverseJointMeanVarianceExponentialProcess_samplePermutation
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (mu : Measure Z) (ell : Z → ℝ)
    (t eta : ℝ) (k : ℕ) (x : Fin N → Z) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ j : Fin N, reverseBesselPrefixSize N k ≤ j.1 → σ j = j) :
    reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta k
        (samplePermutation σ x) =
      reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta k x := by
  unfold reverseJointMeanVarianceExponentialProcess
  rw [reverseJointMeanVarianceScore_samplePermutation
    N hN m mu ell t eta k x σ hσ]

/-- The joint reverse score is a martingale: its two moving coordinates, the
prefix mean and the Bessel variance, are martingales on the same exchangeable
filtration. -/
theorem reverseJointMeanVarianceScore_martingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) :
    Martingale (reverseJointMeanVarianceScore N hN m mu ell t eta)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  let filt := reverseBesselFiltration (Z := Z) N
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let R : ℝ := ∫ z, ell z ∂mu
  let V : ℝ := variance ell mu
  let logPenalty := (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * V)
  let varianceCorrection :=
    Real.exp (-t) * finiteJointMeanVarianceKappa m eta * V
  have hmean : Martingale (reverseMeanProcess N hN ell) filt muN :=
    reverseMeanProcess_martingale_of_measurable_bounded
      mu N hN hell_meas hell
  have hvariance : Martingale (reverseBesselProcess N hN ell) filt muN :=
    reverseBesselProcess_martingale_of_measurable_bounded
      mu N hN hell_meas hell
  have hR : Martingale (fun _ _ ↦ R) filt muN :=
    martingale_const filt muN R
  have hlog : Martingale (fun _ _ ↦ logPenalty) filt muN :=
    martingale_const filt muN logPenalty
  have hcorrection : Martingale (fun _ _ ↦ varianceCorrection) filt muN :=
    martingale_const filt muN varianceCorrection
  have hscore :=
    (((hR.sub hmean).smul (t * (m : ℝ))).sub
      (hvariance.smul (eta * (m : ℝ)))).sub hlog |>.add hcorrection
  change Martingale (reverseJointMeanVarianceScore N hN m mu ell t eta)
    filt muN
  convert hscore using 1
  funext k x
  simp only [reverseJointMeanVarianceScore, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, R, V, logPenalty, varianceCorrection]

omit [MeasurableSpace Z] in
/-- The joint reverse score of a `[0,1]`-valued loss has an upper bound that
does not depend on the path or the reverse time. -/
theorem reverseJointMeanVarianceScore_le_of_bounded
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (R V : ℝ) {ell : Z → ℝ}
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ)
    (k : ℕ) (x : Fin N → Z) :
    t * (m : ℝ) * (R - reverseMeanProcess N hN ell k x) -
        eta * (m : ℝ) * reverseBesselProcess N hN ell k x -
        (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * V) +
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta * V ≤
      |t * (m : ℝ)| * (|R| + 1) + |eta * (m : ℝ)| * (1 / 2) +
        |(m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * V)| +
        |Real.exp (-t) * finiteJointMeanVarianceKappa m eta * V| := by
  have hM := reverseMeanProcess_mem_Icc_of_bounded N hN ell hell k x
  have hB := reverseBesselProcess_mem_Icc_of_bounded N hN hell k x
  have h1 : t * (m : ℝ) * (R - reverseMeanProcess N hN ell k x) ≤
      |t * (m : ℝ)| * (|R| + 1) := by
    calc
      t * (m : ℝ) * (R - reverseMeanProcess N hN ell k x) ≤
          |t * (m : ℝ) * (R - reverseMeanProcess N hN ell k x)| :=
        le_abs_self _
      _ = |t * (m : ℝ)| * |R - reverseMeanProcess N hN ell k x| :=
        abs_mul _ _
      _ ≤ |t * (m : ℝ)| * (|R| + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        calc
          |R - reverseMeanProcess N hN ell k x| ≤
              |R| + |reverseMeanProcess N hN ell k x| := abs_sub _ _
          _ ≤ |R| + 1 := by
            rw [abs_of_nonneg hM.1]
            linarith [hM.2]
  have h2 : -(eta * (m : ℝ) * reverseBesselProcess N hN ell k x) ≤
      |eta * (m : ℝ)| * (1 / 2) := by
    calc
      -(eta * (m : ℝ) * reverseBesselProcess N hN ell k x) ≤
          |eta * (m : ℝ) * reverseBesselProcess N hN ell k x| :=
        neg_le_abs _
      _ = |eta * (m : ℝ)| * |reverseBesselProcess N hN ell k x| :=
        abs_mul _ _
      _ ≤ |eta * (m : ℝ)| * (1 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg hB.1]
        exact hB.2
  have h3 := neg_le_abs ((m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * V))
  have h4 := le_abs_self
    (Real.exp (-t) * finiteJointMeanVarianceKappa m eta * V)
  linarith

/-- The exponential joint reverse process of a measurable `[0,1]`-valued loss
is integrable at every reverse time. -/
theorem reverseJointMeanVarianceExponentialProcess_integrable_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) (k : ℕ) :
    Integrable
      (reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta k)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  have hscore := reverseJointMeanVarianceScore_martingale_of_measurable_bounded
    mu N hN m hell_meas hell t eta
  have hmeas : AEStronglyMeasurable
      (reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta k)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
    (Real.continuous_exp.comp_stronglyMeasurable
      ((hscore.stronglyMeasurable k).mono
        ((reverseBesselFiltration (Z := Z) N).le k))).aestronglyMeasurable
  refine Integrable.of_bound hmeas
    (Real.exp
      (|t * (m : ℝ)| * (|∫ z, ell z ∂mu| + 1) + |eta * (m : ℝ)| * (1 / 2) +
        |(m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu)| +
        |Real.exp (-t) * finiteJointMeanVarianceKappa m eta *
          variance ell mu|))
    (Eventually.of_forall fun x ↦ ?_)
  change ‖Real.exp
    (reverseJointMeanVarianceScore N hN m mu ell t eta k x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (reverseJointMeanVarianceScore_le_of_bounded N hN m
      (∫ z, ell z ∂mu) (variance ell mu) hell t eta k x)

/-- Conditional Jensen turns the exponential of the joint score martingale
into a submartingale under a general iid law. -/
theorem reverseJointMeanVarianceExponentialProcess_submartingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) :
    Submartingale
      (reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  let filt := reverseBesselFiltration (Z := Z) N
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let score := reverseJointMeanVarianceScore N hN m mu ell t eta
  have hscore : Martingale score filt muN :=
    reverseJointMeanVarianceScore_martingale_of_measurable_bounded
      mu N hN m hell_meas hell t eta
  have hadapted : StronglyAdapted filt
      (reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta) := by
    intro k
    exact Real.continuous_exp.comp_stronglyMeasurable
      (hscore.stronglyMeasurable k)
  have hexp_int : ∀ k, Integrable
      (reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta k)
      muN :=
    reverseJointMeanVarianceExponentialProcess_integrable_of_measurable_bounded
      mu N hN m hell_meas hell t eta
  refine submartingale_nat hadapted hexp_int ?_
  intro k
  have hjensen := condJensen_real
    (μ := muN) (m := filt k) (X := score (k + 1)) (φ := Real.exp)
    (filt.le k) convexOn_exp Real.continuous_exp.lowerSemicontinuous
    (hscore.integrable (k + 1)) (hexp_int (k + 1))
  have hstep := hscore.condExp_ae_eq (Nat.le_succ k)
  filter_upwards [hjensen, hstep] with x hj hx
  change Real.exp (score k x) ≤
    condExp (filt k) muN (fun y ↦ Real.exp (score (k + 1) y)) x
  rw [← hx]
  exact hj

/-- The joint reverse exponential is nonnegative. -/
theorem reverseJointMeanVarianceExponentialProcess_nonneg
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (mu : Measure Z) (ell : Z → ℝ)
    (t eta : ℝ) :
    0 ≤ reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta := by
  intro k x
  exact (Real.exp_pos _).le

/-! ### Endpoint and maximal inequality -/

/-- At the end of the reverse epoch, the joint reverse score is the fixed-sample
joint score on the first `m` observations. -/
theorem reverseJointMeanVarianceScore_endpoint {N m : ℕ} (hN : 2 ≤ N)
    (hm : 2 ≤ m ∧ m ≤ N) (mu : Measure Z) (ell : Z → ℝ) (t eta : ℝ)
    (x : Fin N → Z) :
    reverseJointMeanVarianceScore N hN m mu ell t eta (N - m) x =
      jointMeanVarianceScore m mu ell t eta (samplePrefix hm.2 x) := by
  unfold reverseJointMeanVarianceScore
  rw [reverseMeanProcess_sub_eq_prefix hN hm.1 hm.2,
    reverseBesselProcess_sub_eq_prefix hN hm.1 hm.2]
  rfl

/-- The endpoint expectation of the joint reverse exponential is at most one
under a general iid law. -/
theorem reverseJointMeanVarianceEpoch_endpoint_integral_le_one_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {t eta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) :
    (∫ x, reverseJointMeanVarianceExponentialProcess
        N hN m mu ell t eta (N - m) x
      ∂Measure.pi (fun _ : Fin N ↦ mu)) ≤ 1 := by
  let g : (Fin m → Z) → ℝ := fun S ↦
    Real.exp (jointMeanVarianceScore m mu ell t eta S)
  have hg : Measurable g := by
    have hM := measurable_sampleMean_comp (n := m) hell_meas
    have hV := measurable_sampleVarianceBessel_comp (n := m) hell_meas
    change Measurable (fun S : Fin m → Z ↦ Real.exp
      (t * (m : ℝ) * ((∫ z, ell z ∂mu) - sampleMean (fun k ↦ ell (S k))) -
        eta * (m : ℝ) * sampleVarianceBessel (fun k ↦ ell (S k)) -
        (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) +
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta * variance ell mu))
    exact Real.measurable_exp.comp
      (((((measurable_const.sub hM).const_mul _).sub (hV.const_mul _)).sub
        measurable_const).add measurable_const)
  have hprefix := measurePreserving_samplePrefix hm.2 mu
  have hmap := MeasureTheory.integral_map
    (μ := Measure.pi (fun _ : Fin N ↦ mu))
    hprefix.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hprefix.map_eq] at hmap
  calc
    (∫ x, reverseJointMeanVarianceExponentialProcess
        N hN m mu ell t eta (N - m) x
      ∂Measure.pi (fun _ : Fin N ↦ mu)) =
      ∫ x, g (samplePrefix hm.2 x) ∂Measure.pi (fun _ : Fin N ↦ mu) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change Real.exp
            (reverseJointMeanVarianceScore N hN m mu ell t eta (N - m) x) =
          Real.exp
            (jointMeanVarianceScore m mu ell t eta (samplePrefix hm.2 x))
        rw [reverseJointMeanVarianceScore_endpoint hN hm]
    _ = ∫ S, g S ∂Measure.pi (fun _ : Fin m ↦ mu) := hmap.symm
    _ ≤ 1 :=
      jointMeanVarianceScore_expectation_le_one
        mu hm.1 ell hell_meas hell ht heta hkappa

/-- Doob's finite-horizon inequality for the joint reverse exponential under a
general iid law. -/
theorem reverseJointMeanVarianceExponentialProcess_maximal_ineq_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) (ε : ℝ≥0) (r : ℕ) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (r + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVarianceExponentialProcess
              N hN m mu ell t eta k x)} ≤
      ENNReal.ofReal
        (∫ x, reverseJointMeanVarianceExponentialProcess
          N hN m mu ell t eta r x
          ∂Measure.pi (fun _ : Fin N ↦ mu)) := by
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let M := reverseJointMeanVarianceExponentialProcess N hN m mu ell t eta
  have hsub : Submartingale M (reverseBesselFiltration (Z := Z) N) muN :=
    reverseJointMeanVarianceExponentialProcess_submartingale_of_measurable_bounded
      mu N hN m hell_meas hell t eta
  have hnonneg : 0 ≤ M :=
    reverseJointMeanVarianceExponentialProcess_nonneg N hN m mu ell t eta
  have hdoob := MeasureTheory.maximal_ineq hsub hnonneg (ε := ε) r
  have hendpoint :
      ∫ x in {x | (ε : ℝ) ≤
          (Finset.range (r + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ M k x)}, M r x ∂muN ≤
        ∫ x, M r x ∂muN :=
    setIntegral_le_integral (hsub.integrable r)
      (Filter.Eventually.of_forall (fun x ↦ hnonneg r x))
  change ε * muN
      {x | (ε : ℝ) ≤
        (Finset.range (r + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ M k x)} ≤
    ENNReal.ofReal (∫ x, M r x ∂muN)
  exact hdoob.trans (ENNReal.ofReal_le_ofReal hendpoint)

/-- **Joint mean and variance reverse-epoch bound, general law.**  For iid
observations from an arbitrary probability measure and a measurable
`[0,1]`-valued loss, the joint exponential with one endpoint-normalized pair
`(t, eta)` may cross anywhere from prefix size `N` down to `m`, yet threshold
times crossing mass is at most one. -/
theorem reverseJointMeanVarianceEpoch_maximal_le_one_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {t eta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (ε : ℝ≥0) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVarianceExponentialProcess
              N hN m mu ell t eta k x)} ≤
      1 := by
  have hmax :=
    reverseJointMeanVarianceExponentialProcess_maximal_ineq_of_measurable_bounded
      mu N hN m hell_meas hell t eta ε (N - m)
  have hend :=
    reverseJointMeanVarianceEpoch_endpoint_integral_le_one_of_measurable_bounded
      mu hN hm hell_meas hell ht heta hkappa
  calc
    _ ≤ ENNReal.ofReal
        (∫ x, reverseJointMeanVarianceExponentialProcess
          N hN m mu ell t eta (N - m) x
          ∂Measure.pi (fun _ : Fin N ↦ mu)) := hmax
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hend
    _ = 1 := by norm_num

/-- Confidence form of
`reverseJointMeanVarianceEpoch_maximal_le_one_of_measurable_bounded`: the
probability that the joint exponential reaches `1 / delta` anywhere in the
epoch is at most `delta`. -/
theorem reverseJointMeanVarianceEpoch_crossing_mass_le_delta_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {t eta delta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVarianceExponentialProcess
              N hN m mu ell t eta k x)} ≤
      ENNReal.ofReal delta :=
  measure_inv_le_le_ofReal_of_forall_mul_le_one
    (Measure.pi (fun _ : Fin N ↦ mu))
    (fun x ↦ (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ reverseJointMeanVarianceExponentialProcess
        N hN m mu ell t eta k x))
    (fun ε ↦ reverseJointMeanVarianceEpoch_maximal_le_one_of_measurable_bounded
      mu N m hN hm hell_meas hell ht heta hkappa ε)
    hdelta

end

end FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverse
