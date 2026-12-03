/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.ContinuousChangeOfMeasure
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio

/-!
# Gibbs posteriors under a general observation law

The Gibbs posterior at inverse temperature `lam` reweights the prior by
`exp (-lam * Rhat_n θ)`, where `Rhat_n θ` is the mean of the first `n` losses
of the hypothesis `θ`.  It depends on the data.  This module shows that it is
an admissible posterior for `exists_generalInfiniteEmpiricalBernstein_event`
and states the resulting bound.

* A bounded measurable tilt of a probability measure is a probability measure
  that is absolutely continuous with respect to it, its log-likelihood ratio
  is integrable, and its Kullback-Leibler divergence is
  `∫ f d(prior.tilted f) - log ∫ exp f d(prior)`.  For `a ≤ f ≤ b` the
  divergence is at most `b - a`.
* `gibbsPosterior_freeEnergy_le`: the Gibbs posterior minimizes
  `lam * Rhat_n + KL` over all posteriors that are absolutely continuous with
  respect to the prior and have an integrable log-likelihood ratio.
* `exists_gibbsPosteriorEmpiricalBernstein_event`: one event of mass at most
  `delta` serves every sample size `n ≥ 2` and every real `lam`.  The
  temperature is quantified after the path and the sample size, so it may
  depend on both.
* `exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg`: for `0 ≤ lam` the
  Kullback-Leibler term is at most `lam`, which gives a bound with no
  divergence in it.

The hypothesis space is an arbitrary measurable space with a probability
prior.  The observations are iid draws from an arbitrary probability measure,
and the loss is jointly measurable with values in `[0,1]`.

The Gibbs posterior and the identity for its divergence are classical; see
Catoni (2007), *PAC-Bayesian Supervised Classification: The Thermodynamics of
Statistical Learning*, and Alquier (2024), *User-friendly Introduction to
PAC-Bayes Bounds*.
-/

namespace FormalSLT.PACBayes.GeneralObservationGibbsPosterior

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousChangeOfMeasure
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

noncomputable section

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

/-! ### Bounded tilts of a probability measure -/

/-- The exponential of a bounded measurable function is integrable under a
probability measure. -/
theorem integrable_exp_of_mem_Icc
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    Integrable (fun θ ↦ Real.exp (f θ)) prior := by
  refine (integrable_const (Real.exp b)).mono'
    (Real.measurable_exp.comp hf).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (hfb θ).2

/-- A bounded measurable function is integrable under a probability
measure. -/
theorem integrable_of_mem_Icc
    (nu : Measure Θ) [IsProbabilityMeasure nu] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    Integrable f nu := by
  refine (integrable_const (max |a| |b|)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs (hfb θ).1 (hfb θ).2

/-- A bounded measurable tilt of a probability measure is a probability
measure. -/
theorem isProbabilityMeasure_tilted_of_mem_Icc
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    IsProbabilityMeasure (prior.tilted f) :=
  isProbabilityMeasure_tilted (integrable_exp_of_mem_Icc prior hf hfb)

/-- Under the tilted measure, the log-likelihood ratio of a bounded tilt
against the prior is the tilt minus the log normalizer. -/
theorem llr_tilted_ae_eq
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    llr (prior.tilted f) prior =ᵐ[prior.tilted f]
      fun θ ↦ f θ - Real.log (∫ θ, Real.exp (f θ) ∂prior) := by
  have hprior : llr (prior.tilted f) prior =ᵐ[prior]
      fun θ ↦ f θ - Real.log (∫ θ, Real.exp (f θ) ∂prior) := by
    filter_upwards [llr_tilted_left (Measure.AbsolutelyContinuous.refl prior)
      (integrable_exp_of_mem_Icc prior hf hfb) hf.aemeasurable,
      llr_self prior] with θ hθ hself
    rw [hθ, hself]
    simp
  exact (tilted_absolutelyContinuous prior f).ae_eq hprior

/-- The log-likelihood ratio of a bounded tilt against the prior is integrable
under the tilted measure. -/
theorem integrable_llr_tilted_of_mem_Icc
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    Integrable (llr (prior.tilted f) prior) (prior.tilted f) := by
  haveI := isProbabilityMeasure_tilted_of_mem_Icc prior hf hfb
  refine (integrable_congr (llr_tilted_ae_eq prior hf hfb)).mpr ?_
  exact (integrable_of_mem_Icc (prior.tilted f) hf hfb).sub (integrable_const _)

/-- **Kullback-Leibler divergence of a bounded tilt.**  It is the tilted mean
of the tilt minus the log normalizer. -/
theorem toReal_klDiv_tilted_of_mem_Icc
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    (InformationTheory.klDiv (prior.tilted f) prior).toReal =
      (∫ θ, f θ ∂prior.tilted f) -
        Real.log (∫ θ, Real.exp (f θ) ∂prior) := by
  haveI := isProbabilityMeasure_tilted_of_mem_Icc prior hf hfb
  rw [InformationTheory.toReal_klDiv_of_measure_eq
      (tilted_absolutelyContinuous prior f) (by simp),
    integral_congr_ae (llr_tilted_ae_eq prior hf hfb),
    integral_sub (integrable_of_mem_Icc (prior.tilted f) hf hfb)
      (integrable_const _)]
  simp

/-- The Kullback-Leibler divergence of a tilt with values in `[a, b]` is at
most `b - a`. -/
theorem toReal_klDiv_tilted_le
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b) :
    (InformationTheory.klDiv (prior.tilted f) prior).toReal ≤ b - a := by
  haveI := isProbabilityMeasure_tilted_of_mem_Icc prior hf hfb
  have hmean : (∫ θ, f θ ∂prior.tilted f) ≤ b := by
    calc (∫ θ, f θ ∂prior.tilted f)
        ≤ ∫ _θ, b ∂prior.tilted f :=
          integral_mono (integrable_of_mem_Icc (prior.tilted f) hf hfb)
            (integrable_const b) fun θ ↦ (hfb θ).2
      _ = b := by simp
  have hnormalizer : Real.exp a ≤ ∫ θ, Real.exp (f θ) ∂prior := by
    calc Real.exp a = ∫ _θ, Real.exp a ∂prior := by simp
      _ ≤ ∫ θ, Real.exp (f θ) ∂prior :=
          integral_mono (integrable_const _)
            (integrable_exp_of_mem_Icc prior hf hfb)
            fun θ ↦ Real.exp_le_exp.mpr (hfb θ).1
  have hlog : a ≤ Real.log (∫ θ, Real.exp (f θ) ∂prior) := by
    calc a = Real.log (Real.exp a) := (Real.log_exp a).symm
      _ ≤ Real.log (∫ θ, Real.exp (f θ) ∂prior) :=
          Real.log_le_log (Real.exp_pos a) hnormalizer
  rw [toReal_klDiv_tilted_of_mem_Icc prior hf hfb]
  linarith

/-- **A bounded tilt minimizes the free energy.**  For a bounded measurable
`f`, the tilted measure minimizes `KL(rho, prior) - ∫ f d(rho)` over the
probability measures `rho` that are absolutely continuous with respect to the
prior and have an integrable log-likelihood ratio. -/
theorem tilted_freeEnergy_le
    (prior : Measure Θ) [IsProbabilityMeasure prior] {f : Θ → ℝ}
    (hf : Measurable f) {a b : ℝ} (hfb : ∀ θ, f θ ∈ Set.Icc a b)
    (rho : Measure Θ) [IsProbabilityMeasure rho] (hrho : rho ≪ prior)
    (hllr : Integrable (llr rho prior) rho) :
    (InformationTheory.klDiv (prior.tilted f) prior).toReal -
        (∫ θ, f θ ∂prior.tilted f) ≤
      (InformationTheory.klDiv rho prior).toReal - ∫ θ, f θ ∂rho := by
  have hdv := continuous_donsker_varadhan rho prior hrho f
    (integrable_exp_of_mem_Icc prior hf hfb)
    (integrable_of_mem_Icc rho hf hfb) hllr
  rw [toReal_klDiv_tilted_of_mem_Icc prior hf hfb]
  linarith

/-! ### The sample mean of the losses of one hypothesis -/

omit [MeasurableSpace Θ] [MeasurableSpace Z] in
/-- The mean of finitely many values in `[0,1]` is in `[0,1]`. -/
theorem sampleMean_mem_Icc {n : ℕ} {v : Fin n → ℝ}
    (hv : ∀ k, v k ∈ Set.Icc (0 : ℝ) 1) :
    sampleMean v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold sampleMean
  have hsum0 : 0 ≤ ∑ k, v k := Finset.sum_nonneg fun k _ ↦ (hv k).1
  have hsum1 : ∑ k, v k ≤ (n : ℝ) := by
    calc ∑ k, v k ≤ ∑ _k : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (hv k).2
      _ = (n : ℝ) := by simp
  refine ⟨div_nonneg hsum0 (Nat.cast_nonneg n), ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp
  · exact (div_le_one (by exact_mod_cast hn)).mpr hsum1

/-- For a jointly measurable loss, the mean loss on a fixed sample is
measurable in the hypothesis. -/
theorem measurable_sampleMean_loss {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell)) {n : ℕ} (S : Fin n → Z) :
    Measurable fun θ ↦ sampleMean (fun k : Fin n ↦ ell θ (S k)) := by
  have hsum : Measurable fun θ ↦ ∑ k : Fin n, ell θ (S k) :=
    Finset.measurable_sum _ fun k _ ↦
      hell_meas.comp (measurable_id.prodMk measurable_const)
  exact hsum.div_const _

/-! ### The Gibbs posterior -/

/-- The tilt of the Gibbs posterior: minus `lam` times the mean of the first
`n` losses along the path `x`. -/
def gibbsTilt (ell : Θ → Z → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → Z) : Θ → ℝ :=
  fun θ ↦ -lam * sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))

/-- The Gibbs posterior at inverse temperature `lam` for the first `n` observations of `x`:
the prior tilted by `gibbsTilt`.  With `lam = beta * n` the tilt is `-beta` times the sum of the
losses.  For bounded measurable losses see `isProbabilityMeasure_gibbsPosterior`. -/
def gibbsPosterior (prior : Measure Θ) (ell : Θ → Z → ℝ) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) : Measure Θ :=
  prior.tilted (gibbsTilt ell n lam x)

theorem measurable_gibbsTilt {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell)) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) :
    Measurable (gibbsTilt ell n lam x) :=
  (measurable_sampleMean_loss hell_meas (natSamplePrefix n x)).const_mul (-lam)

omit [MeasurableSpace Θ] [MeasurableSpace Z] in
/-- The Gibbs tilt takes values in `[-|lam|, |lam|]`. -/
theorem gibbsTilt_mem_Icc_abs {ell : Θ → Z → ℝ}
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) (θ : Θ) :
    gibbsTilt ell n lam x θ ∈ Set.Icc (-|lam|) |lam| := by
  have hmean := sampleMean_mem_Icc
    (v := fun k : Fin n ↦ ell θ (natSamplePrefix n x k)) fun k ↦ hell θ _
  have habs : |gibbsTilt ell n lam x θ| ≤ |lam| := by
    unfold gibbsTilt
    rw [abs_mul, abs_neg, abs_of_nonneg hmean.1]
    exact mul_le_of_le_one_right (abs_nonneg lam) hmean.2
  exact abs_le.mp habs

omit [MeasurableSpace Θ] [MeasurableSpace Z] in
/-- For `0 ≤ lam` the Gibbs tilt takes values in `[-lam, 0]`. -/
theorem gibbsTilt_mem_Icc_of_nonneg {ell : Θ → Z → ℝ}
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℕ → Z) (θ : Θ) :
    gibbsTilt ell n lam x θ ∈ Set.Icc (-lam) 0 := by
  have hmean := sampleMean_mem_Icc
    (v := fun k : Fin n ↦ ell θ (natSamplePrefix n x k)) fun k ↦ hell θ _
  unfold gibbsTilt
  constructor
  · nlinarith [hmean.1, hmean.2]
  · nlinarith [hmean.1, hmean.2]

/-- The Gibbs posterior is a probability measure. -/
theorem isProbabilityMeasure_gibbsPosterior
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) :
    IsProbabilityMeasure (gibbsPosterior prior ell n lam x) :=
  isProbabilityMeasure_tilted_of_mem_Icc prior
    (measurable_gibbsTilt hell_meas n lam x)
    (gibbsTilt_mem_Icc_abs hell n lam x)

omit [MeasurableSpace Z] in
/-- The Gibbs posterior is absolutely continuous with respect to the prior. -/
theorem gibbsPosterior_absolutelyContinuous
    (prior : Measure Θ) (ell : Θ → Z → ℝ) (n : ℕ) (lam : ℝ) (x : ℕ → Z) :
    gibbsPosterior prior ell n lam x ≪ prior :=
  tilted_absolutelyContinuous prior _

/-- The log-likelihood ratio of the Gibbs posterior against the prior is
integrable under the Gibbs posterior. -/
theorem integrable_llr_gibbsPosterior
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) :
    Integrable (llr (gibbsPosterior prior ell n lam x) prior)
      (gibbsPosterior prior ell n lam x) :=
  integrable_llr_tilted_of_mem_Icc prior
    (measurable_gibbsTilt hell_meas n lam x)
    (gibbsTilt_mem_Icc_abs hell n lam x)

/-- **Kullback-Leibler divergence of the Gibbs posterior.**  It is `-lam`
times the Gibbs average of the empirical risk, minus the log partition
function. -/
theorem toReal_klDiv_gibbsPosterior
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z) :
    (InformationTheory.klDiv (gibbsPosterior prior ell n lam x) prior).toReal =
      -lam * (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
          ∂gibbsPosterior prior ell n lam x) -
        Real.log (∫ θ, Real.exp
          (-lam * sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k)))
          ∂prior) := by
  unfold gibbsPosterior
  rw [toReal_klDiv_tilted_of_mem_Icc prior
    (measurable_gibbsTilt hell_meas n lam x)
    (gibbsTilt_mem_Icc_abs hell n lam x)]
  simp only [gibbsTilt, integral_const_mul]

/-- For `0 ≤ lam` the Kullback-Leibler divergence of the Gibbs posterior from
the prior is at most `lam`. -/
theorem toReal_klDiv_gibbsPosterior_le
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : ℕ → Z) :
    (InformationTheory.klDiv (gibbsPosterior prior ell n lam x) prior).toReal ≤
      lam := by
  have h := toReal_klDiv_tilted_le prior
    (measurable_gibbsTilt hell_meas n lam x)
    (gibbsTilt_mem_Icc_of_nonneg hell n hlam x)
  unfold gibbsPosterior
  linarith

/-- **The Gibbs posterior minimizes `lam * Rhat_n + KL`.**  Among the
probability measures that are absolutely continuous with respect to the prior
and have an integrable log-likelihood ratio, the Gibbs posterior has the
smallest value of `lam` times the average empirical risk plus the
Kullback-Leibler divergence from the prior. -/
theorem gibbsPosterior_freeEnergy_le
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (lam : ℝ)
    (x : ℕ → Z)
    (rho : Measure Θ) [IsProbabilityMeasure rho] (hrho : rho ≪ prior)
    (hllr : Integrable (llr rho prior) rho) :
    lam * (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
          ∂gibbsPosterior prior ell n lam x) +
        (InformationTheory.klDiv
          (gibbsPosterior prior ell n lam x) prior).toReal ≤
      lam * (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
          ∂rho) +
        (InformationTheory.klDiv rho prior).toReal := by
  have h := tilted_freeEnergy_le prior
    (measurable_gibbsTilt hell_meas n lam x)
    (gibbsTilt_mem_Icc_abs hell n lam x) rho hrho hllr
  unfold gibbsPosterior
  simp only [gibbsTilt, integral_const_mul] at h
  linarith

/-! ### The bound -/

/-- **All-sample-size empirical-Bernstein PAC-Bayes for the Gibbs posterior
under a general observation law.**

Let `mu` be a probability measure on `Z`, `prior` a probability measure on
`Θ`, and `ell` a jointly measurable loss with values in `[0,1]`.  For
`0 < delta < 1` one measurable set of infinite iid paths has mass at most
`delta`.  Off it, every `n ≥ 2` and every real `lam` satisfy

`R < Rhat_n + (5/2) sqrt(Vhat_n * L_n / n) + 5 L_n / n`

for the Gibbs posterior `gibbsPosterior prior ell n lam x`, where `R`, `Rhat_n`
and `Vhat_n` are its averages of the population risk, of the mean of the first
`n` losses and of their Bessel variance, and `L_n` is
`continuousInfiniteEmpiricalBernsteinComplexity`.  The temperature `lam` is
quantified after the path and the sample size, so it may depend on both. -/
theorem exists_gibbsPosteriorEmpiricalBernstein_event
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ lam : ℝ,
        (∫ θ, (∫ z, ell θ z ∂mu) ∂gibbsPosterior prior ell n lam x) <
          (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
            ∂gibbsPosterior prior ell n lam x) +
            (5 / 2 : ℝ) * Real.sqrt
              ((∫ θ, sampleVarianceBessel
                  (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
                ∂gibbsPosterior prior ell n lam x) *
                continuousInfiniteEmpiricalBernsteinComplexity
                  n delta prior (gibbsPosterior prior ell n lam x) /
                (n : ℝ)) +
            5 * continuousInfiniteEmpiricalBernsteinComplexity
              n delta prior (gibbsPosterior prior ell n lam x) / (n : ℝ) := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_generalInfiniteEmpiricalBernstein_event
      mu prior hell_meas hell hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn lam
  exact hE x hx n hn (gibbsPosterior prior ell n lam x)
    (isProbabilityMeasure_gibbsPosterior prior hell_meas hell n lam x)
    (gibbsPosterior_absolutelyContinuous prior ell n lam x)
    (integrable_llr_gibbsPosterior prior hell_meas hell n lam x)

/-- **The Gibbs bound with no divergence term.**

For `0 ≤ lam` the Kullback-Leibler divergence of the Gibbs posterior from the
prior is at most `lam`.  Off the event of
`exists_gibbsPosteriorEmpiricalBernstein_event`, every `n ≥ 2` and every
`0 ≤ lam` satisfy the bound with complexity
`lam + log(r (r+1)^2 / delta)`, `r = Nat.log 2 n`. -/
theorem exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ lam : ℝ, 0 ≤ lam →
        (∫ θ, (∫ z, ell θ z ∂mu) ∂gibbsPosterior prior ell n lam x) <
          (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
            ∂gibbsPosterior prior ell n lam x) +
            (5 / 2 : ℝ) * Real.sqrt
              ((∫ θ, sampleVarianceBessel
                  (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
                ∂gibbsPosterior prior ell n lam x) *
                (lam + Real.log
                  ((((Nat.log 2 n : ℕ) : ℝ) *
                      (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
                (n : ℝ)) +
            5 * (lam + Real.log
              ((((Nat.log 2 n : ℕ) : ℝ) *
                  (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
              (n : ℝ) := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_gibbsPosteriorEmpiricalBernstein_event
      mu prior hell_meas hell hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn lam hlam
  have hbound := hE x hx n hn lam
  have hkl := toReal_klDiv_gibbsPosterior_le prior hell_meas hell n hlam x
  have hL : continuousInfiniteEmpiricalBernsteinComplexity
      n delta prior (gibbsPosterior prior ell n lam x) ≤
      lam + Real.log
        ((((Nat.log 2 n : ℕ) : ℝ) *
            (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta) := by
    unfold continuousInfiniteEmpiricalBernsteinComplexity
    linarith
  have hV : 0 ≤ ∫ θ, sampleVarianceBessel
      (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
      ∂gibbsPosterior prior ell n lam x :=
    integral_nonneg fun θ ↦ sampleVarianceBessel_nonneg hn _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt := Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL hV) hn0)
  have hlinear := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 5)) hn0
  linarith [mul_le_mul_of_nonneg_left hsqrt (by norm_num : (0 : ℝ) ≤ 5 / 2)]

end

end FormalSLT.PACBayes.GeneralObservationGibbsPosterior
