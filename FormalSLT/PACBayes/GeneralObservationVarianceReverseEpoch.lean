/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationVarianceMGF
import FormalSLT.PACBayes.FiniteEmpiricalVarianceReverseEpoch

/-!
# A reverse-time empirical-variance epoch bound under a general observation law

`FiniteEmpiricalVarianceReverseEpoch` controls the Bessel sample variance over
a whole block of sample sizes when the observation type is finite.  This module
proves the same statements for iid observations from an arbitrary probability
measure on an arbitrary measurable space.

The hypotheses on the loss are measurability and values in `[0,1]`.  The
reverse filtration, the reverse Bessel process, its exponential transform and
the deterministic epoch penalty are the existing definitions; only the
observation law changes.

The proof has the same three ingredients as the finite one:

* the reverse Bessel martingale, now with measurability and integrability
  supplied by the loss hypotheses instead of finiteness;
* Doob's finite-horizon maximal inequality;
* the endpoint moment bound
  `empiricalVariance_normalizedLowerTailMGF_le_one`.

For fixed `2 ≤ m ≤ N` and fixed `eta ≥ 0`, one exponential crossing controls
every prefix size from `N` down to `m`.  This is an offline finite-horizon
epoch theorem for one loss function.  It does not mix hypotheses or tilts,
stitch epochs, or state a PAC-Bayes bound.
-/

namespace FormalSLT.PACBayes.GeneralObservationVarianceReverse

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.Concentration.SubGamma
open FormalSLT.PACBayes.FiniteEmpiricalVariance
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationVarianceMGF

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-! ### Measurability and integrability of the prefix statistic -/

/-- The prefix Bessel variance of a measurable loss is measurable on the
horizon product space. -/
theorem measurable_prefixBesselVariance_ambient {N t : ℕ} (ht : t ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell) :
    Measurable (prefixBesselVariance ht ell) := by
  have hcoord : Measurable
      (fun (x : Fin N → Z) (k : Fin t) ↦ ell (samplePrefix ht x k)) :=
    measurable_pi_lambda _ fun k ↦
      hell_meas.comp (measurable_pi_apply (Fin.castLE ht k))
  exact continuous_sampleVarianceBessel.measurable.comp hcoord

/-- The prefix Bessel variance of a measurable loss is measurable for the
exchangeable reverse sigma algebra at the same prefix size. -/
theorem measurable_prefixBesselVariance_of_measurable {N t : ℕ} (ht : t ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell) :
    Measurable[prefixExchangeableSpace (Z := Z) N t]
      (prefixBesselVariance ht ell) := by
  intro s hs
  rw [measurableSet_prefixExchangeableSpace_iff]
  refine ⟨measurable_prefixBesselVariance_ambient ht hell_meas hs,
    fun σ ↦ ?_⟩
  ext x
  simp only [Set.mem_preimage]
  rw [prefixBesselVariance_samplePermutation ht ell x
    (σ : Equiv.Perm (Fin N)) σ.property]

omit [MeasurableSpace Z] in
/-- For a `[0,1]`-valued loss and prefix size at least two, the prefix Bessel
variance lies in `[0,1/2]`. -/
theorem prefixBesselVariance_mem_Icc_of_bounded {N t : ℕ} (ht_two : 2 ≤ t)
    (ht : t ≤ N) {ell : Z → ℝ} (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (x : Fin N → Z) :
    prefixBesselVariance ht ell x ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨sampleVarianceBessel_nonneg ht_two _,
    finiteEmpiricalVariance_le_half ht_two (fun _ : Unit ↦ ell) ()
      (samplePrefix ht x) (fun _ ↦ hell _)⟩

/-- The prefix Bessel variance of a measurable `[0,1]`-valued loss is
integrable under every iid product law. -/
theorem integrable_prefixBesselVariance_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu] {N t : ℕ} (ht_two : 2 ≤ t)
    (ht : t ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (prefixBesselVariance ht ell)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  Integrable.of_bound
    (measurable_prefixBesselVariance_ambient ht hell_meas).aestronglyMeasurable
    (1 / 2)
    (Eventually.of_forall fun x ↦ by
      have h := prefixBesselVariance_mem_Icc_of_bounded ht_two ht hell x
      rw [Real.norm_eq_abs, abs_of_nonneg h.1]
      exact h.2)

/-! ### The reverse conditional-expectation step -/

/-- The leave-one-out identity gives the defining set-integral identity for
one reverse conditional-expectation step under a general iid law. -/
theorem setIntegral_prefixBesselVariance_succ_eq_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N n : ℕ} (hn : 2 ≤ n) (h : n + 1 ≤ N) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {s : Set (Fin N → Z)}
    (hs : MeasurableSet[prefixExchangeableSpace (Z := Z) N (n + 1)] s) :
    ∫ x in s, prefixBesselVariance h ell x
        ∂(Measure.pi (fun _ : Fin N ↦ mu)) =
      ∫ x in s, prefixBesselVariance ((Nat.le_succ n).trans h) ell x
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
          prefixBesselVariance ((Nat.le_succ n).trans h) ell
            (samplePermutation (horizonDeletionPermutation h r) x))
        (muN.restrict s) := by
    refine Integrable.of_bound
      ((measurable_prefixBesselVariance_ambient
        ((Nat.le_succ n).trans h) hell_meas).comp
          (samplePermutation
            (horizonDeletionPermutation h r)).measurable).aestronglyMeasurable
      (1 / 2) (Eventually.of_forall fun x ↦ ?_)
    have hb := prefixBesselVariance_mem_Icc_of_bounded hn
      ((Nat.le_succ n).trans h) hell
      (samplePermutation (horizonDeletionPermutation h r) x)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  calc
    ∫ x in s, prefixBesselVariance h ell x ∂muN =
        ∫ x in s,
          ((∑ r : Fin (n + 1),
              prefixBesselVariance ((Nat.le_succ n).trans h) ell
                (samplePermutation (horizonDeletionPermutation h r) x)) /
            (n + 1 : ℝ)) ∂muN := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall
            (prefixBesselVariance_eq_average_horizonDeletion hn h ell)
    _ = (∑ r : Fin (n + 1),
          ∫ x in s,
            prefixBesselVariance ((Nat.le_succ n).trans h) ell
              (samplePermutation (horizonDeletionPermutation h r) x) ∂muN) /
          (n + 1 : ℝ) := by
            rw [integral_div]
            rw [integral_finsetSum Finset.univ (fun r _ ↦ hint r)]
    _ = (∑ _r : Fin (n + 1),
          ∫ x in s,
            prefixBesselVariance ((Nat.le_succ n).trans h) ell x ∂muN) /
          (n + 1 : ℝ) := by
            apply congrArg (fun z : ℝ ↦ z / (n + 1 : ℝ))
            refine Finset.sum_congr rfl (fun r _ ↦ ?_)
            exact setIntegral_comp_samplePermutation_eq mu
              (horizonDeletionPermutation h r)
              (prefixBesselVariance ((Nat.le_succ n).trans h) ell) hs' (hinv r)
    _ = ∫ x in s,
          prefixBesselVariance ((Nat.le_succ n).trans h) ell x ∂muN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            have hne : (n + 1 : ℝ) ≠ 0 := by positivity
            norm_num [Nat.cast_add]
            exact mul_div_cancel_left₀ _ hne

/-- **Reverse conditional-expectation step, general law.**  Under an iid
product law, the Bessel variance of the first `n + 1` observations is the
conditional expectation of the Bessel variance of the first `n` observations
given the sigma algebra that forgets the order of the first `n + 1` values. -/
theorem prefixBesselVariance_ae_eq_condExp_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N n : ℕ} (hn : 2 ≤ n) (h : n + 1 ≤ N) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    prefixBesselVariance h ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N (n + 1))
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixBesselVariance ((Nat.le_succ n).trans h) ell) := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  haveI : IsProbabilityMeasure muN := by
    dsimp [muN]
    infer_instance
  have hsource : Integrable
      (prefixBesselVariance ((Nat.le_succ n).trans h) ell) muN :=
    integrable_prefixBesselVariance_of_measurable_bounded mu hn
      ((Nat.le_succ n).trans h) hell_meas hell
  have hcandidate : Integrable (prefixBesselVariance h ell) muN :=
    integrable_prefixBesselVariance_of_measurable_bounded mu
      (hn.trans (Nat.le_succ n)) h hell_meas hell
  have hm := prefixExchangeableSpace_le (Z := Z) N (n + 1)
  change prefixBesselVariance h ell =ᵐ[muN]
    condExp (prefixExchangeableSpace (Z := Z) N (n + 1)) muN
      (prefixBesselVariance ((Nat.le_succ n).trans h) ell)
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hsource
    (fun _s _hs _hfinite ↦ hcandidate.integrableOn)
    (fun s hs _hfinite ↦ ?_)
    (measurable_prefixBesselVariance_of_measurable h
      hell_meas).aestronglyMeasurable
  exact setIntegral_prefixBesselVariance_succ_eq_of_measurable_bounded
    mu hn h hell_meas hell hs

/-! ### The reverse Bessel martingale -/

/-- The reverse Bessel process of a measurable loss is adapted to the
exchangeable reverse filtration. -/
theorem reverseBesselProcess_stronglyAdapted_of_measurable
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell) :
    StronglyAdapted (reverseBesselFiltration (Z := Z) N)
      (reverseBesselProcess N hN ell) := by
  intro k
  exact (measurable_prefixBesselVariance_of_measurable
    (reverseBesselPrefixSize_le hN k) hell_meas).stronglyMeasurable

/-- The reverse Bessel process of a measurable `[0,1]`-valued loss is
integrable at every reverse time. -/
theorem reverseBesselProcess_integrable_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu] (N : ℕ) (hN : 2 ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    Integrable (reverseBesselProcess N hN ell k)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  integrable_prefixBesselVariance_of_measurable_bounded mu
    (reverseBesselPrefixSize_two_le N k) (reverseBesselPrefixSize_le hN k)
    hell_meas hell

omit [MeasurableSpace Z] in
/-- The reverse Bessel process of a `[0,1]`-valued loss lies in `[0,1/2]`. -/
theorem reverseBesselProcess_mem_Icc_of_bounded (N : ℕ) (hN : 2 ≤ N)
    {ell : Z → ℝ} (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ)
    (x : Fin N → Z) :
    reverseBesselProcess N hN ell k x ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  prefixBesselVariance_mem_Icc_of_bounded
    (reverseBesselPrefixSize_two_le N k) (reverseBesselPrefixSize_le hN k)
    hell x

omit [MeasurableSpace Z] in
private theorem prefixBesselVariance_eq_of_size_eq' {N t u : ℕ}
    (ht : t ≤ N) (hu : u ≤ N) (ell : Z → ℝ) (htu : t = u) :
    prefixBesselVariance ht ell = prefixBesselVariance hu ell := by
  subst u
  rfl

private theorem prefixBesselVariance_ae_eq_condExp_of_succ_eq'
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N t u : ℕ} (hu_two : 2 ≤ u) (ht : t ≤ N) (hu : u ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (hsucc : u + 1 = t) :
    prefixBesselVariance ht ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N t)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixBesselVariance hu ell) := by
  subst t
  simpa only using
    (prefixBesselVariance_ae_eq_condExp_of_measurable_bounded
      mu hu_two ht hell_meas hell)

/-- One reverse step of the Bessel process is a conditional expectation under
a general iid law. -/
theorem reverseBesselProcess_ae_eq_condExp_succ_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    reverseBesselProcess N hN ell k =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (reverseBesselFiltration (Z := Z) N k)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (reverseBesselProcess N hN ell (k + 1)) := by
  let t := reverseBesselPrefixSize N k
  let u := reverseBesselPrefixSize N (k + 1)
  have ht_two : 2 ≤ t := reverseBesselPrefixSize_two_le N k
  have hu_two : 2 ≤ u := reverseBesselPrefixSize_two_le N (k + 1)
  have htN : t ≤ N := reverseBesselPrefixSize_le hN k
  have huN : u ≤ N := reverseBesselPrefixSize_le hN (k + 1)
  have hut : u ≤ t := reverseBesselPrefixSize_antitone N (Nat.le_succ k)
  by_cases ht : t = 2
  · have hu : u = 2 := le_antisymm (ht ▸ hut) hu_two
    have hsame :
        reverseBesselProcess N hN ell (k + 1) =
          reverseBesselProcess N hN ell k := by
      have hsize : reverseBesselPrefixSize N (k + 1) =
          reverseBesselPrefixSize N k := hu.trans ht.symm
      unfold reverseBesselProcess
      exact prefixBesselVariance_eq_of_size_eq' _ _ ell hsize
    rw [hsame]
    rw [condExp_of_stronglyMeasurable
      ((reverseBesselFiltration (Z := Z) N).le k)
      (reverseBesselProcess_stronglyAdapted_of_measurable N hN hell_meas k)
      (reverseBesselProcess_integrable_of_measurable_bounded
        mu N hN hell_meas hell k)]
  · have hsucc : u + 1 = t := by
      dsimp [t, u, reverseBesselPrefixSize] at *
      omega
    change prefixBesselVariance htN ell =ᵐ[Measure.pi (fun _ : Fin N ↦ mu)]
      condExp (prefixExchangeableSpace (Z := Z) N t)
        (Measure.pi (fun _ : Fin N ↦ mu))
        (prefixBesselVariance huN ell)
    exact prefixBesselVariance_ae_eq_condExp_of_succ_eq' mu hu_two htN huN
      hell_meas hell hsucc

/-- **Finite-horizon reverse Bessel martingale, general law.**  Under an iid
product law on an arbitrary measurable space, the Bessel variances of a
measurable `[0,1]`-valued loss at prefix sizes `N, N - 1, ..., 2`, followed by
a tail held constant at size two, form a martingale in reverse sample-size
time. -/
theorem reverseBesselProcess_martingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    Martingale (reverseBesselProcess N hN ell)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) :=
  martingale_nat
    (reverseBesselProcess_stronglyAdapted_of_measurable N hN hell_meas)
    (reverseBesselProcess_integrable_of_measurable_bounded
      mu N hN hell_meas hell)
    (reverseBesselProcess_ae_eq_condExp_succ_of_measurable_bounded
      mu N hN hell_meas hell)

/-! ### Exponential transform and maximal inequality -/

/-- A fixed affine transform of the reverse Bessel martingale is a martingale
under a general iid law. -/
theorem reverseBesselAffineScore_martingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) :
    Martingale (reverseBesselAffineScore N hN ell center lam penalty)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  let filt := reverseBesselFiltration (Z := Z) N
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  have hvariance : Martingale (reverseBesselProcess N hN ell) filt muN :=
    reverseBesselProcess_martingale_of_measurable_bounded
      mu N hN hell_meas hell
  have hcenter : Martingale (fun _ _ ↦ center) filt muN :=
    martingale_const filt muN center
  have hpenalty : Martingale (fun _ _ ↦ penalty) filt muN :=
    martingale_const filt muN penalty
  have hscore := (hcenter.sub hvariance).smul lam |>.sub hpenalty
  change Martingale (reverseBesselAffineScore N hN ell center lam penalty)
    filt muN
  convert hscore using 1
  funext k x
  simp only [reverseBesselAffineScore, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]

omit [MeasurableSpace Z] in
/-- The affine reverse score of a `[0,1]`-valued loss has an upper bound that
does not depend on the path or the reverse time. -/
theorem reverseBesselAffineScore_le_of_bounded (N : ℕ) (hN : 2 ≤ N)
    {ell : Z → ℝ} (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) (k : ℕ) (x : Fin N → Z) :
    reverseBesselAffineScore N hN ell center lam penalty k x ≤
      |lam| * (|center| + 1 / 2) + |penalty| := by
  have hV := reverseBesselProcess_mem_Icc_of_bounded N hN hell k x
  have hdiff : |center - reverseBesselProcess N hN ell k x| ≤
      |center| + 1 / 2 := by
    calc
      |center - reverseBesselProcess N hN ell k x| ≤
          |center| + |reverseBesselProcess N hN ell k x| := abs_sub _ _
      _ ≤ |center| + 1 / 2 := by
        rw [abs_of_nonneg hV.1]
        linarith [hV.2]
  have hprod : lam * (center - reverseBesselProcess N hN ell k x) ≤
      |lam| * (|center| + 1 / 2) := by
    calc
      lam * (center - reverseBesselProcess N hN ell k x) ≤
          |lam * (center - reverseBesselProcess N hN ell k x)| :=
        le_abs_self _
      _ = |lam| * |center - reverseBesselProcess N hN ell k x| :=
        abs_mul _ _
      _ ≤ |lam| * (|center| + 1 / 2) :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg lam)
  have hpen : -penalty ≤ |penalty| := neg_le_abs penalty
  unfold reverseBesselAffineScore
  linarith

/-- The exponential reverse Bessel process of a measurable `[0,1]`-valued
loss is integrable at every reverse time. -/
theorem reverseBesselExponentialProcess_integrable_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) (k : ℕ) :
    Integrable
      (reverseBesselExponentialProcess N hN ell center lam penalty k)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  have hscore_meas : Measurable
      (reverseBesselAffineScore N hN ell center lam penalty k) := by
    have hV : Measurable (reverseBesselProcess N hN ell k) :=
      measurable_prefixBesselVariance_ambient
        (reverseBesselPrefixSize_le hN k) hell_meas
    unfold reverseBesselAffineScore
    exact ((measurable_const.sub hV).const_mul lam).sub measurable_const
  refine Integrable.of_bound
    (Real.measurable_exp.comp hscore_meas).aestronglyMeasurable
    (Real.exp (|lam| * (|center| + 1 / 2) + |penalty|))
    (Eventually.of_forall fun x ↦ ?_)
  change ‖Real.exp
    (reverseBesselAffineScore N hN ell center lam penalty k x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr
    (reverseBesselAffineScore_le_of_bounded N hN hell center lam penalty k x)

/-- Conditional Jensen makes the exponential of the affine reverse score a
submartingale under a general iid law. -/
theorem reverseBesselExponentialProcess_submartingale_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) :
    Submartingale
      (reverseBesselExponentialProcess N hN ell center lam penalty)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  let filt := reverseBesselFiltration (Z := Z) N
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let score := reverseBesselAffineScore N hN ell center lam penalty
  have hscore : Martingale score filt muN :=
    reverseBesselAffineScore_martingale_of_measurable_bounded
      mu N hN hell_meas hell center lam penalty
  have hadapted : StronglyAdapted filt
      (reverseBesselExponentialProcess N hN ell center lam penalty) := by
    intro k
    exact Real.continuous_exp.comp_stronglyMeasurable
      (hscore.stronglyMeasurable k)
  have hexp_int : ∀ k, Integrable
      (reverseBesselExponentialProcess N hN ell center lam penalty k) muN :=
    reverseBesselExponentialProcess_integrable_of_measurable_bounded
      mu N hN hell_meas hell center lam penalty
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

/-- Doob's finite-horizon inequality for the reverse-Bessel exponential
submartingale under a general iid law. -/
theorem reverseBesselExponentialProcess_maximal_ineq_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) (ε : ℝ≥0) (r : ℕ) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (r + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess
              N hN ell center lam penalty k x)} ≤
      ENNReal.ofReal
        (∫ x, reverseBesselExponentialProcess
          N hN ell center lam penalty r x
          ∂Measure.pi (fun _ : Fin N ↦ mu)) := by
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let M := reverseBesselExponentialProcess N hN ell center lam penalty
  have hsub : Submartingale M (reverseBesselFiltration (Z := Z) N) muN :=
    reverseBesselExponentialProcess_submartingale_of_measurable_bounded
      mu N hN hell_meas hell center lam penalty
  have hnonneg : 0 ≤ M :=
    reverseBesselExponentialProcess_nonneg N hN ell center lam penalty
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

/-- Epoch form of the maximal inequality: reverse times `0, ..., N - m`
correspond to prefix sizes `N, ..., m` when `2 ≤ m ≤ N`. -/
theorem reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (center lam penalty : ℝ) (ε : ℝ≥0) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess
              N hN ell center lam penalty k x)} ≤
      ENNReal.ofReal
        (∫ x, Real.exp
          (lam * (center - prefixBesselVariance hm.2 ell x) - penalty)
          ∂Measure.pi (fun _ : Fin N ↦ mu)) := by
  simpa only [reverseBesselExponentialProcess_epoch_endpoint N m hN hm ell
    center lam penalty] using
      (reverseBesselExponentialProcess_maximal_ineq_of_measurable_bounded
        mu N hN hell_meas hell center lam penalty ε (N - m))

/-! ### The fixed-epoch sample-variance bound -/

/-- The endpoint expectation of a reverse Bessel epoch is at most one under a
general iid law.  The proof transports the horizon law to the prefix law and
invokes the general sample-variance moment bound. -/
theorem reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N m : ℕ} (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {eta : ℝ} (heta : 0 ≤ eta) :
    (∫ x, Real.exp
        (eta * (m : ℝ) *
            (variance ell mu - prefixBesselVariance hm.2 ell x) -
          reverseBesselEpochPenalty m eta (variance ell mu))
        ∂Measure.pi (fun _ : Fin N ↦ mu)) ≤ 1 := by
  let g : (Fin m → Z) → ℝ := fun S ↦ Real.exp
    (eta * (m : ℝ) *
        (variance ell mu - sampleVarianceBessel (fun k ↦ ell (S k))) -
      eta ^ (2 : Nat) * (m : ℝ) ^ (2 : Nat) * variance ell mu /
        (2 * ((m : ℝ) - 1)))
  have hg : Measurable g :=
    Real.measurable_exp.comp
      (((measurable_const.sub
        (measurable_sampleVarianceBessel_comp hell_meas)).const_mul _).sub
          measurable_const)
  have hprefix := measurePreserving_samplePrefix hm.2 mu
  have hmap := MeasureTheory.integral_map
    (μ := Measure.pi (fun _ : Fin N ↦ mu))
    hprefix.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hprefix.map_eq] at hmap
  calc
    (∫ x, Real.exp
        (eta * (m : ℝ) *
            (variance ell mu - prefixBesselVariance hm.2 ell x) -
          reverseBesselEpochPenalty m eta (variance ell mu))
        ∂Measure.pi (fun _ : Fin N ↦ mu)) =
      ∫ x, g (samplePrefix hm.2 x) ∂Measure.pi (fun _ : Fin N ↦ mu) := rfl
    _ = ∫ S, g S ∂Measure.pi (fun _ : Fin m ↦ mu) := hmap.symm
    _ ≤ 1 :=
      empiricalVariance_normalizedLowerTailMGF_le_one
        mu hm.1 ell hell_meas hell heta

/-- **Empirical-variance reverse-epoch crossing bound, general law.**  For iid
observations from an arbitrary probability measure and a measurable
`[0,1]`-valued loss, the lower-tail Bessel exponential with one fixed
endpoint-normalized coefficient may cross anywhere from prefix size `N` down
to `m`, yet threshold times crossing mass is at most one. -/
theorem reverseBesselEpoch_maximal_le_one_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {eta : ℝ} (heta : 0 ≤ eta) (ε : ℝ≥0) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN ell
              (variance ell mu) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta (variance ell mu)) k x)} ≤
      1 := by
  have hmax :=
    reverseBesselExponentialProcess_epoch_maximal_ineq_of_measurable_bounded
      mu N m hN hm hell_meas hell (variance ell mu) (eta * (m : ℝ))
      (reverseBesselEpochPenalty m eta (variance ell mu)) ε
  have hend := reverseBesselEpoch_endpoint_integral_le_one_of_measurable_bounded
    mu hm hell_meas hell heta
  calc
    _ ≤ ENNReal.ofReal
        (∫ x, Real.exp
          ((eta * (m : ℝ)) *
              (variance ell mu - prefixBesselVariance hm.2 ell x) -
            reverseBesselEpochPenalty m eta (variance ell mu))
          ∂Measure.pi (fun _ : Fin N ↦ mu)) := hmax
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hend
    _ = 1 := by norm_num

/-- Confidence form of
`reverseBesselEpoch_maximal_le_one_of_measurable_bounded`: the probability
that the endpoint-normalized exponential crosses `1 / delta` anywhere in the
epoch is at most `delta`. -/
theorem reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {eta delta : ℝ} (heta : 0 ≤ eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN ell
              (variance ell mu) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta (variance ell mu)) k x)} ≤
      ENNReal.ofReal delta := by
  let ε : ℝ≥0 := ⟨delta⁻¹, inv_nonneg.mpr hdelta.le⟩
  let d : ℝ≥0∞ := ENNReal.ofReal delta
  have hscaled := reverseBesselEpoch_maximal_le_one_of_measurable_bounded
    mu N m hN hm hell_meas hell heta ε
  have hεReal : (ε : ℝ) = delta⁻¹ := rfl
  have hε : (ε : ℝ≥0∞) = d⁻¹ := by
    calc
      (ε : ℝ≥0∞) = ENNReal.ofReal delta⁻¹ := by
        symm
        exact ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hdelta.le)
      _ = d⁻¹ := by rw [ENNReal.ofReal_inv_of_pos hdelta]
  have hscaled' : d⁻¹ * Measure.pi (fun _ : Fin N ↦ mu)
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN ell
              (variance ell mu) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta (variance ell mu)) k x)} ≤
      1 := by
    rw [hε] at hscaled
    rw [hεReal] at hscaled
    exact hscaled
  have hd0 : d ≠ 0 := by
    simpa [d] using (ENNReal.ofReal_ne_zero_iff.mpr hdelta)
  have hdtop : d ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    Measure.pi (fun _ : Fin N ↦ mu)
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN ell
              (variance ell mu) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta (variance ell mu)) k x)} =
      d * (d⁻¹ * Measure.pi (fun _ : Fin N ↦ mu)
        {x | delta⁻¹ ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseBesselExponentialProcess N hN ell
              (variance ell mu) (eta * (m : ℝ))
              (reverseBesselEpochPenalty m eta (variance ell mu)) k x)}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hd0 hdtop, one_mul]
    _ ≤ d * 1 := mul_le_mul_right hscaled' d
    _ = ENNReal.ofReal delta := by simp [d]

end

end FormalSLT.PACBayes.GeneralObservationVarianceReverse
