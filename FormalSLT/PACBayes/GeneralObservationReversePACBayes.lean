/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverseEpoch
import FormalSLT.PACBayes.TimeUniformContinuousPACBayes

/-!
# Reverse-epoch empirical-Bernstein PAC-Bayes under a general observation law

`ContinuousJointMeanVarianceReversePACBayes` mixes the joint reverse mean and
Bessel-variance exponential over a measurable hypothesis space and applies the
Donsker-Varadhan change of measure, for a finite observation type.  This
module proves the same statements for iid observations from an arbitrary
probability measure.

The one new hypothesis is joint measurability of the loss,
`Measurable (Function.uncurry ell)`.  On a finite observation type with
measurable singletons every function of the sample is measurable, so
measurability of each `θ ↦ ell θ z` was enough.  Here joint measurability supplies

* measurability in the hypothesis of the population risk and variance,
* joint measurability of the reverse score in the hypothesis and the sample,
* measurability of the prior mixture for the exchangeable filtration, and
* the Fubini steps for the submartingale property and the endpoint bound.

The main results are the crossing bound
`reverseJointMeanVarianceBadPaths_mass_le_delta` and the risk bound
`reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem`, which holds off
the crossing event for every prefix size in the epoch and every posterior that
is absolutely continuous with respect to the prior and has an integrable
log-likelihood ratio.

This is a single-epoch theorem with a fixed tilt.  It does not select a tilt,
stitch epochs or state a square-root boundary.
-/

namespace FormalSLT.PACBayes.GeneralObservationReversePACBayes

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.FiniteJointMeanVariancePACBayes
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.FiniteProductMeasureBridge
open FormalSLT.PACBayes.TimeUniformContinuous
open FormalSLT.PACBayes.GeneralObservationTransfer
open FormalSLT.PACBayes.GeneralObservationVarianceMGF
open FormalSLT.PACBayes.GeneralObservationVarianceReverse
open FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF
open FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverse

noncomputable section

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

/-! ### Measurability in the hypothesis -/

/-- Every section of a jointly measurable loss is measurable. -/
theorem measurable_section_of_uncurry {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell)) (θ : Θ) :
    Measurable (ell θ) :=
  hell_meas.comp measurable_prodMk_left

/-- The population risk of a jointly measurable loss is measurable in the
hypothesis. -/
theorem measurable_populationRisk {mu : Measure Z} [SFinite mu]
    {ell : Θ → Z → ℝ} (hell_meas : Measurable (Function.uncurry ell)) :
    Measurable (fun θ ↦ ∫ z, ell θ z ∂mu) :=
  (hell_meas.stronglyMeasurable.integral_prod_right).measurable

/-- The population variance of a jointly measurable `[0,1]`-valued loss is
measurable in the hypothesis. -/
theorem measurable_populationVariance
    (mu : Measure Z) [IsProbabilityMeasure mu] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun θ ↦ variance (ell θ) mu) := by
  have h2 : Measurable (Function.uncurry (fun θ z ↦ ell θ z ^ 2)) :=
    hell_meas.pow_const 2
  have heq : (fun θ ↦ variance (ell θ) mu) =
      fun θ ↦ (∫ z, ell θ z ^ 2 ∂mu) - (∫ z, ell θ z ∂mu) ^ 2 := by
    funext θ
    exact variance_eq_secondMoment_sub_sq mu
      (measurable_section_of_uncurry hell_meas θ) (hell θ)
  rw [heq]
  exact (measurable_populationRisk h2).sub
    ((measurable_populationRisk hell_meas).pow_const 2)

/-- The variance of a measurable `[0,1]`-valued loss lies in `[0,1]`. -/
theorem variance_mem_Icc_of_measurable_bounded
    (mu : Measure Z) [IsProbabilityMeasure mu] {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    variance ell mu ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨variance_nonneg ell mu, ?_⟩
  rw [variance_eq_secondMoment_sub_sq mu hell_meas hell]
  have h2 := integral_mem_Icc_of_mem_Icc mu (hell_meas.pow_const 2)
    (fun z ↦ sq_mem_Icc_of_mem_Icc (hell z))
  linarith [h2.2, sq_nonneg (∫ z, ell z ∂mu)]

/-- The prefix mean is jointly measurable in the hypothesis and the sample. -/
theorem measurable_prefixSampleMean_uncurry {N u : ℕ} (hu : u ≤ N)
    {ell : Θ → Z → ℝ} (hell_meas : Measurable (Function.uncurry ell)) :
    Measurable (fun q : Θ × (Fin N → Z) ↦
      prefixSampleMean hu (ell q.1) q.2) := by
  have hcoord : Measurable
      (fun (q : Θ × (Fin N → Z)) (j : Fin u) ↦
        ell q.1 (samplePrefix hu q.2 j)) :=
    measurable_pi_lambda _ fun j ↦
      hell_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply (Fin.castLE hu j)).comp measurable_snd))
  exact continuous_sampleMean.measurable.comp hcoord

/-- The prefix Bessel variance is jointly measurable in the hypothesis and the
sample. -/
theorem measurable_prefixBesselVariance_uncurry {N u : ℕ} (hu : u ≤ N)
    {ell : Θ → Z → ℝ} (hell_meas : Measurable (Function.uncurry ell)) :
    Measurable (fun q : Θ × (Fin N → Z) ↦
      prefixBesselVariance hu (ell q.1) q.2) := by
  have hcoord : Measurable
      (fun (q : Θ × (Fin N → Z)) (j : Fin u) ↦
        ell q.1 (samplePrefix hu q.2 j)) :=
    measurable_pi_lambda _ fun j ↦
      hell_meas.comp (measurable_fst.prodMk
        ((measurable_pi_apply (Fin.castLE hu j)).comp measurable_snd))
  exact continuous_sampleVarianceBessel.measurable.comp hcoord

/-- The joint reverse score is jointly measurable in the hypothesis and the
sample. -/
theorem measurable_reverseJointMeanVarianceScore_uncurry
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ) (k : ℕ) :
    Measurable (fun q : Θ × (Fin N → Z) ↦
      reverseJointMeanVarianceScore N hN m mu (ell q.1) t eta k q.2) := by
  have hR : Measurable (fun q : Θ × (Fin N → Z) ↦ ∫ z, ell q.1 z ∂mu) :=
    (measurable_populationRisk hell_meas).comp measurable_fst
  have hV : Measurable (fun q : Θ × (Fin N → Z) ↦ variance (ell q.1) mu) :=
    (measurable_populationVariance mu hell_meas hell).comp measurable_fst
  have hM : Measurable (fun q : Θ × (Fin N → Z) ↦
      reverseMeanProcess N hN (ell q.1) k q.2) :=
    measurable_prefixSampleMean_uncurry
      (reverseBesselPrefixSize_le hN k) hell_meas
  have hB : Measurable (fun q : Θ × (Fin N → Z) ↦
      reverseBesselProcess N hN (ell q.1) k q.2) :=
    measurable_prefixBesselVariance_uncurry
      (reverseBesselPrefixSize_le hN k) hell_meas
  change Measurable (fun q : Θ × (Fin N → Z) ↦
    t * (m : ℝ) * ((∫ z, ell q.1 z ∂mu) -
        reverseMeanProcess N hN (ell q.1) k q.2) -
      eta * (m : ℝ) * reverseBesselProcess N hN (ell q.1) k q.2 -
      (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance (ell q.1) mu) +
      Real.exp (-t) * finiteJointMeanVarianceKappa m eta *
        variance (ell q.1) mu)
  exact ((((hR.sub hM).const_mul _).sub (hB.const_mul _)).sub
    (((hV.const_mul _).const_add _).log.const_mul _)).add (hV.const_mul _)

/-! ### A bound on the score that is uniform over hypotheses -/

/-- An absolute bound on the joint reverse score that depends only on the
endpoint and the two tilts. -/
def reverseJointMeanVarianceScoreBound (m : ℕ) (t eta : ℝ) : ℝ :=
  |t * (m : ℝ)| + |eta * (m : ℝ)| * (1 / 2) +
    (m : ℝ) * (Real.exp t - 1 - t) +
    |Real.exp (-t) * finiteJointMeanVarianceKappa m eta|

/-- The joint reverse score of a measurable `[0,1]`-valued loss is bounded in
absolute value, uniformly over the loss, the path and the reverse time. -/
theorem abs_reverseJointMeanVarianceScore_le
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Z → ℝ}
    (hell_meas : Measurable ell) (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) (k : ℕ) (x : Fin N → Z) :
    |reverseJointMeanVarianceScore N hN m mu ell t eta k x| ≤
      reverseJointMeanVarianceScoreBound m t eta := by
  have hR := integral_mem_Icc_of_mem_Icc mu hell_meas hell
  have hV := variance_mem_Icc_of_measurable_bounded mu hell_meas hell
  have hM := reverseMeanProcess_mem_Icc_of_bounded N hN ell hell k x
  have hB := reverseBesselProcess_mem_Icc_of_bounded N hN hell k x
  have hc : 0 ≤ Real.exp t - 1 - t := by
    linarith [Real.add_one_le_exp t]
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hcV : 0 ≤ (Real.exp t - 1 - t) * variance ell mu := mul_nonneg hc hV.1
  have hcV_le : (Real.exp t - 1 - t) * variance ell mu ≤
      Real.exp t - 1 - t := by
    calc
      (Real.exp t - 1 - t) * variance ell mu ≤ (Real.exp t - 1 - t) * 1 :=
        mul_le_mul_of_nonneg_left hV.2 hc
      _ = Real.exp t - 1 - t := mul_one _
  have h1 : |t * (m : ℝ) *
      ((∫ z, ell z ∂mu) - reverseMeanProcess N hN ell k x)| ≤
        |t * (m : ℝ)| := by
    rw [abs_mul]
    have hdiff : |(∫ z, ell z ∂mu) - reverseMeanProcess N hN ell k x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hR.1, hR.2, hM.1, hM.2]
    calc
      |t * (m : ℝ)| * |(∫ z, ell z ∂mu) - reverseMeanProcess N hN ell k x| ≤
          |t * (m : ℝ)| * 1 :=
        mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = |t * (m : ℝ)| := mul_one _
  have h2 : |eta * (m : ℝ) * reverseBesselProcess N hN ell k x| ≤
      |eta * (m : ℝ)| * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg hB.1]
    exact mul_le_mul_of_nonneg_left hB.2 (abs_nonneg _)
  have hlog_nonneg :
      0 ≤ Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) :=
    Real.log_nonneg (by linarith)
  have hlog_le : Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) ≤
      Real.exp t - 1 - t := by
    have hpos : 0 < 1 + (Real.exp t - 1 - t) * variance ell mu := by linarith
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have h3 : |(m : ℝ) *
      Real.log (1 + (Real.exp t - 1 - t) * variance ell mu)| ≤
        (m : ℝ) * (Real.exp t - 1 - t) := by
    rw [abs_of_nonneg (mul_nonneg hm hlog_nonneg)]
    exact mul_le_mul_of_nonneg_left hlog_le hm
  have h4 : |Real.exp (-t) * finiteJointMeanVarianceKappa m eta *
      variance ell mu| ≤
        |Real.exp (-t) * finiteJointMeanVarianceKappa m eta| := by
    rw [abs_mul, abs_of_nonneg hV.1]
    calc
      |Real.exp (-t) * finiteJointMeanVarianceKappa m eta| * variance ell mu ≤
          |Real.exp (-t) * finiteJointMeanVarianceKappa m eta| * 1 :=
        mul_le_mul_of_nonneg_left hV.2 (abs_nonneg _)
      _ = |Real.exp (-t) * finiteJointMeanVarianceKappa m eta| := mul_one _
  obtain ⟨h1l, h1u⟩ := abs_le.mp h1
  obtain ⟨h2l, h2u⟩ := abs_le.mp h2
  obtain ⟨h3l, h3u⟩ := abs_le.mp h3
  obtain ⟨h4l, h4u⟩ := abs_le.mp h4
  change |t * (m : ℝ) *
        ((∫ z, ell z ∂mu) - reverseMeanProcess N hN ell k x) -
      eta * (m : ℝ) * reverseBesselProcess N hN ell k x -
      (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) +
      Real.exp (-t) * finiteJointMeanVarianceKappa m eta * variance ell mu| ≤
    |t * (m : ℝ)| + |eta * (m : ℝ)| * (1 / 2) +
      (m : ℝ) * (Real.exp t - 1 - t) +
      |Real.exp (-t) * finiteJointMeanVarianceKappa m eta|
  rw [abs_le]
  constructor <;> linarith

/-! ### Integrability -/

/-- For a fixed path, the joint reverse score is integrable in the hypothesis
under every probability measure. -/
theorem reverseJointMeanVarianceScore_integrable_parameter
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) (k : ℕ) (x : Fin N → Z) :
    Integrable
      (fun θ ↦ reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x)
      posterior := by
  have hmeas : Measurable
      (fun θ ↦ reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x) :=
    (measurable_reverseJointMeanVarianceScore_uncurry
      mu N hN m hell_meas hell t eta k).comp measurable_prodMk_right
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (reverseJointMeanVarianceScoreBound m t eta)
    (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_reverseJointMeanVarianceScore_le mu N hN m
    (measurable_section_of_uncurry hell_meas θ) (hell θ) t eta k x

/-- For a fixed path, the exponential of the joint reverse score is integrable
in the hypothesis under every probability measure. -/
theorem reverseJointMeanVarianceExponential_integrable_parameter
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : ℝ) (k : ℕ) (x : Fin N → Z) :
    Integrable
      (fun θ ↦ Real.exp
        (reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x))
      prior := by
  have hmeas : Measurable
      (fun θ ↦ Real.exp
        (reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x)) :=
    Real.measurable_exp.comp
      ((measurable_reverseJointMeanVarianceScore_uncurry
        mu N hN m hell_meas hell t eta k).comp measurable_prodMk_right)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (reverseJointMeanVarianceScoreBound m t eta))
    (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (abs_reverseJointMeanVarianceScore_le mu N hN m
      (measurable_section_of_uncurry hell_meas θ) (hell θ) t eta k x))

/-- The joint reverse exponential is integrable over the product of a
probability prior and any finite measure on paths. -/
theorem reverseJointMeanVarianceExponentialProcess_integrable_prod
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (nu : Measure (Fin N → Z)) [IsFiniteMeasure nu] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ) (k : ℕ) :
    Integrable
      (fun q : Θ × (Fin N → Z) ↦
        reverseJointMeanVarianceExponentialProcess
          N hN m mu (ell q.1) t eta k q.2)
      (prior.prod nu) := by
  have hmeas : Measurable
      (fun q : Θ × (Fin N → Z) ↦
        Real.exp
          (reverseJointMeanVarianceScore N hN m mu (ell q.1) t eta k q.2)) :=
    Real.measurable_exp.comp
      (measurable_reverseJointMeanVarianceScore_uncurry
        mu N hN m hell_meas hell t eta k)
  change Integrable
    (fun q : Θ × (Fin N → Z) ↦
      Real.exp
        (reverseJointMeanVarianceScore N hN m mu (ell q.1) t eta k q.2))
    (prior.prod nu)
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (reverseJointMeanVarianceScoreBound m t eta))
    (Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (abs_reverseJointMeanVarianceScore_le mu N hN m
      (measurable_section_of_uncurry hell_meas q.1) (hell q.1) t eta k q.2))

/-! ### The prior mixture -/

/-- Prior integral of the joint reverse exponential process. -/
def reverseJointMeanVariancePriorMixture
    (prior : Measure Θ) (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Θ → Z → ℝ) (t eta : ℝ) :
    ℕ → (Fin N → Z) → ℝ :=
  continuousPriorMixtureProcess prior
    (fun θ ↦ reverseJointMeanVarianceExponentialProcess
      N hN m mu (ell θ) t eta)

/-- The prior mixture is nonnegative. -/
theorem reverseJointMeanVariancePriorMixture_nonneg
    (prior : Measure Θ) (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Θ → Z → ℝ) (t eta : ℝ) :
    0 ≤ reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta := by
  intro k x
  exact integral_nonneg fun θ ↦
    reverseJointMeanVarianceExponentialProcess_nonneg
      N hN m mu (ell θ) t eta k x

/-- Integrating a jointly measurable family of prefix-permutation-invariant
functions over the hypothesis gives a function that is measurable for the
prefix-exchangeable sigma algebra. -/
theorem measurable_prefixExchangeable_integral_of_invariant_of_measurable
    (prior : Measure Θ) [SFinite prior] {N u : ℕ}
    (f : Θ → (Fin N → Z) → ℝ)
    (hf_meas : Measurable (Function.uncurry f))
    (hf : ∀ θ x (σ : Equiv.Perm (Fin N)),
      (∀ j : Fin N, u ≤ j.1 → σ j = j) →
        f θ (samplePermutation σ x) = f θ x) :
    Measurable[prefixExchangeableSpace (Z := Z) N u]
      (fun x ↦ ∫ θ, f θ x ∂prior) := by
  intro s hs
  rw [measurableSet_prefixExchangeableSpace_iff]
  refine ⟨hf_meas.stronglyMeasurable.integral_prod_left.measurable hs,
    fun σ ↦ ?_⟩
  ext x
  simp only [Set.mem_preimage]
  have hint :
      (∫ θ, f θ (samplePermutation (σ : Equiv.Perm (Fin N)) x) ∂prior) =
        ∫ θ, f θ x ∂prior := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun θ ↦
      hf θ x (σ : Equiv.Perm (Fin N)) σ.property
  rw [hint]

/-- The prior mixture is adapted to the exchangeable reverse filtration. -/
theorem reverseJointMeanVariancePriorMixture_stronglyAdapted
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ) :
    StronglyAdapted (reverseBesselFiltration (Z := Z) N)
      (reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta) := by
  intro k
  have hjoint : Measurable
      (Function.uncurry (fun (θ : Θ) (x : Fin N → Z) ↦
        reverseJointMeanVarianceExponentialProcess
          N hN m mu (ell θ) t eta k x)) :=
    Real.measurable_exp.comp
      (measurable_reverseJointMeanVarianceScore_uncurry
        mu N hN m hell_meas hell t eta k)
  change StronglyMeasurable[
    prefixExchangeableSpace (Z := Z) N (reverseBesselPrefixSize N k)]
    (fun x ↦ ∫ θ,
      reverseJointMeanVarianceExponentialProcess
        N hN m mu (ell θ) t eta k x ∂prior)
  exact (measurable_prefixExchangeable_integral_of_invariant_of_measurable
    prior
    (fun θ x ↦ reverseJointMeanVarianceExponentialProcess
      N hN m mu (ell θ) t eta k x)
    hjoint
    (fun θ x σ hσ ↦
      reverseJointMeanVarianceExponentialProcess_samplePermutation
        N hN m mu (ell θ) t eta k x σ hσ)).stronglyMeasurable

/-- **The prior mixture is a reverse submartingale, general law.**  For a
jointly measurable `[0,1]`-valued loss, adaptedness and every Fubini
integrability condition are derived from the hypotheses. -/
theorem reverseJointMeanVariancePriorMixture_submartingale
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ) :
    Submartingale
      (reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta)
      (reverseBesselFiltration (Z := Z) N)
      (Measure.pi (fun _ : Fin N ↦ mu)) := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  haveI : IsProbabilityMeasure muN := by
    dsimp [muN]
    infer_instance
  let M : Θ → ℕ → (Fin N → Z) → ℝ := fun θ ↦
    reverseJointMeanVarianceExponentialProcess N hN m mu (ell θ) t eta
  have hprod (k : ℕ) : Integrable
      (fun q : Θ × (Fin N → Z) ↦ M q.1 k q.2) (prior.prod muN) :=
    reverseJointMeanVarianceExponentialProcess_integrable_prod
      prior mu N hN m muN hell_meas hell t eta k
  have hcurrent (k : ℕ) : Integrable
      (fun q : (Fin N → Z) × Θ ↦ M q.2 k q.1) (muN.prod prior) := by
    simpa [Function.comp_def] using (hprod k).swap
  have hrestrict (k : ℕ) {s : Set (Fin N → Z)} : Integrable
      (fun q : (Fin N → Z) × Θ ↦ M q.2 k q.1)
      ((muN.restrict s).prod prior) :=
    (hcurrent k).mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hmix (k : ℕ) :
      Integrable (continuousPriorMixtureProcess prior M k) muN :=
    (hcurrent k).integral_prod_left
  have hfixed : ∀ᵐ θ ∂prior,
      Submartingale (M θ) (reverseBesselFiltration (Z := Z) N) muN :=
    Filter.Eventually.of_forall fun θ ↦
      reverseJointMeanVarianceExponentialProcess_submartingale_of_measurable_bounded
        mu N hN m (measurable_section_of_uncurry hell_meas θ) (hell θ) t eta
  change Submartingale (continuousPriorMixtureProcess prior M)
    (reverseBesselFiltration (Z := Z) N) muN
  exact continuousPriorMixture_submartingale
    (reverseJointMeanVariancePriorMixture_stronglyAdapted
      prior mu N hN m hell_meas hell t eta)
    hmix
    (fun k ↦ hprod (k + 1))
    (fun k _s _hs _hfinite ↦ hrestrict (k + 1))
    hcurrent
    (fun k _s _hs _hfinite ↦ hrestrict k)
    hfixed

/-- The endpoint expectation of the prior mixture is at most one. -/
theorem reverseJointMeanVariancePriorMixture_endpoint_integral_le_one
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {t eta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) :
    (∫ x, reverseJointMeanVariancePriorMixture
        prior N hN m mu ell t eta (N - m) x
      ∂Measure.pi (fun _ : Fin N ↦ mu)) ≤ 1 := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  haveI : IsProbabilityMeasure muN := by
    dsimp [muN]
    infer_instance
  let M : Θ → (Fin N → Z) → ℝ := fun θ x ↦
    reverseJointMeanVarianceExponentialProcess
      N hN m mu (ell θ) t eta (N - m) x
  have hM : Integrable (Function.uncurry M) (prior.prod muN) :=
    reverseJointMeanVarianceExponentialProcess_integrable_prod
      prior mu N hN m muN hell_meas hell t eta (N - m)
  have hcomponent (θ : Θ) : (∫ x, M θ x ∂muN) ≤ 1 :=
    reverseJointMeanVarianceEpoch_endpoint_integral_le_one_of_measurable_bounded
      mu hN hm (measurable_section_of_uncurry hell_meas θ) (hell θ)
      ht heta hkappa
  calc
    (∫ x, reverseJointMeanVariancePriorMixture
        prior N hN m mu ell t eta (N - m) x ∂muN) =
        ∫ θ, ∫ x, M θ x ∂muN ∂prior :=
      (integral_integral_swap (μ := prior) (ν := muN) (f := M) hM).symm
    _ ≤ ∫ _θ : Θ, (1 : ℝ) ∂prior :=
      integral_mono hM.integral_prod_left (integrable_const 1) hcomponent
    _ = 1 := by simp

/-! ### The crossing event -/

/-- Paths on which the prior mixture reaches `1 / delta` somewhere in the
epoch. -/
def reverseJointMeanVarianceBadPaths
    (prior : Measure Θ) (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Θ → Z → ℝ) (t eta delta : ℝ) :
    Set (Fin N → Z) :=
  {x | delta⁻¹ ≤
    (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ reverseJointMeanVariancePriorMixture
        prior N hN m mu ell t eta k x)}

/-- Doob's maximal inequality and the endpoint bound control the crossing of
the prior mixture. -/
theorem reverseJointMeanVariancePriorMixture_maximal_le_one
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {t eta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (ε : ℝ≥0) :
    ε * Measure.pi (fun _ : Fin N ↦ mu)
        {x | (ε : ℝ) ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ reverseJointMeanVariancePriorMixture
              prior N hN m mu ell t eta k x)} ≤ 1 := by
  let muN := Measure.pi (fun _ : Fin N ↦ mu)
  let M := reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta
  have hsub : Submartingale M (reverseBesselFiltration (Z := Z) N) muN :=
    reverseJointMeanVariancePriorMixture_submartingale
      prior mu N hN m hell_meas hell t eta
  have hnonneg : 0 ≤ M :=
    reverseJointMeanVariancePriorMixture_nonneg prior N hN m mu ell t eta
  have hdoob := MeasureTheory.maximal_ineq hsub hnonneg (ε := ε) (N - m)
  have hset :
      ∫ x in {x | (ε : ℝ) ≤
          (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
            (fun k ↦ M k x)}, M (N - m) x ∂muN ≤
        ∫ x, M (N - m) x ∂muN :=
    setIntegral_le_integral (hsub.integrable (N - m))
      (Filter.Eventually.of_forall (fun x ↦ hnonneg (N - m) x))
  have hend : (∫ x, M (N - m) x ∂muN) ≤ 1 :=
    reverseJointMeanVariancePriorMixture_endpoint_integral_le_one
      prior mu hN hm hell_meas hell ht heta hkappa
  calc
    ε * muN {x | (ε : ℝ) ≤
        (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
          (fun k ↦ M k x)} ≤
      ENNReal.ofReal
        (∫ x in {x | (ε : ℝ) ≤
            (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
              (fun k ↦ M k x)}, M (N - m) x ∂muN) := hdoob
    _ ≤ ENNReal.ofReal (∫ x, M (N - m) x ∂muN) :=
      ENNReal.ofReal_le_ofReal hset
    _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hend
    _ = 1 := by norm_num

/-- **Crossing bound for the prior mixture, general law.**  For iid
observations from an arbitrary probability measure and a jointly measurable
`[0,1]`-valued loss, the crossing event of one reverse epoch has mass at most
`delta`.  The event does not depend on any posterior. -/
theorem reverseJointMeanVarianceBadPaths_mass_le_delta
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {t eta delta : ℝ} (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa m eta) (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        (reverseJointMeanVarianceBadPaths prior N hN m mu ell t eta delta) ≤
      ENNReal.ofReal delta :=
  measure_inv_le_le_ofReal_of_forall_mul_le_one
    (Measure.pi (fun _ : Fin N ↦ mu))
    (fun x ↦ (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
      (fun k ↦ reverseJointMeanVariancePriorMixture
        prior N hN m mu ell t eta k x))
    (fun ε ↦ reverseJointMeanVariancePriorMixture_maximal_le_one
      prior mu N m hN hm hell_meas hell ht heta hkappa ε)
    hdelta

/-! ### Change of measure -/

/-- Off the crossing event, every posterior that is absolutely continuous with
respect to the prior and has an integrable log-likelihood ratio satisfies the
score inequality with one Kullback-Leibler term, at every reverse time in the
epoch. -/
theorem reverseJointMeanVariance_posteriorScore_lt_of_not_mem
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {t eta delta : ℝ} (hdelta : 0 < delta) (x : Fin N → Z)
    (hx : x ∉ reverseJointMeanVarianceBadPaths
      prior N hN m mu ell t eta delta)
    (k : ℕ) (hk : k ≤ N - m)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x
        ∂posterior) <
      (InformationTheory.klDiv posterior prior).toReal +
        Real.log (1 / delta) := by
  let M := reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta
  have hexp_int := reverseJointMeanVarianceExponential_integrable_parameter
    prior mu N hN m hell_meas hell t eta k x
  have hscore_int := reverseJointMeanVarianceScore_integrable_parameter
    posterior mu N hN m hell_meas hell t eta k x
  have hk_mem : k ∈ Finset.range (N - m + 1) := by
    simpa only [Finset.mem_range, Nat.lt_add_one_iff] using hk
  have hM_lt : M k x < 1 / delta := by
    have hnot : ¬ delta⁻¹ ≤
        (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ M j x) := hx
    have hsup_lt :
        (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
          (fun j ↦ M j x) < delta⁻¹ := lt_of_not_ge hnot
    have hle := Finset.le_sup' (fun j ↦ M j x) hk_mem
    simpa only [one_div] using hle.trans_lt hsup_lt
  have hM_pos : 0 < M k x := integral_exp_pos hexp_int
  have hinv_pos : 0 < (1 : ℝ) / delta := one_div_pos.mpr hdelta
  have hlog_lt : Real.log (M k x) < Real.log (1 / delta) :=
    Real.strictMonoOn_log hM_pos hinv_pos hM_lt
  have hdv :
      (∫ θ, reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x
          ∂posterior) ≤
        (InformationTheory.klDiv posterior prior).toReal +
          Real.log (M k x) :=
    ContinuousChangeOfMeasure.continuous_donsker_varadhan
      posterior prior hposteriorPrior
      (fun θ ↦ reverseJointMeanVarianceScore N hN m mu (ell θ) t eta k x)
      hexp_int hscore_int hllr
  linarith

/-! ### The risk form -/

/-- For a fixed path, the prefix mean is measurable in the hypothesis. -/
theorem measurable_prefixSampleMean_parameter {N u : ℕ} (hu : u ≤ N)
    {ell : Θ → Z → ℝ} (hell_meas : Measurable (Function.uncurry ell))
    (x : Fin N → Z) :
    Measurable (fun θ ↦ prefixSampleMean hu (ell θ) x) := by
  have hcoord : Measurable
      (fun (θ : Θ) (j : Fin u) ↦ ell θ (samplePrefix hu x j)) :=
    measurable_pi_lambda _ fun _ ↦ hell_meas.of_uncurry_right
  exact continuous_sampleMean.measurable.comp hcoord

/-- For a fixed path, the prefix Bessel variance is measurable in the
hypothesis. -/
theorem measurable_prefixBesselVariance_parameter {N u : ℕ} (hu : u ≤ N)
    {ell : Θ → Z → ℝ} (hell_meas : Measurable (Function.uncurry ell))
    (x : Fin N → Z) :
    Measurable (fun θ ↦ prefixBesselVariance hu (ell θ) x) := by
  have hcoord : Measurable
      (fun (θ : Θ) (j : Fin u) ↦ ell θ (samplePrefix hu x j)) :=
    measurable_pi_lambda _ fun _ ↦ hell_meas.of_uncurry_right
  exact continuous_sampleVarianceBessel.measurable.comp hcoord

/-- The population risk is integrable in the hypothesis under every
probability measure. -/
theorem integrable_populationRisk_parameter
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    (mu : Measure Z) [IsProbabilityMeasure mu] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) :
    Integrable (fun θ ↦ ∫ z, ell θ z ∂mu) posterior := by
  refine Integrable.of_bound
    (measurable_populationRisk hell_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun θ ↦ ?_)
  have hR := integral_mem_Icc_of_mem_Icc mu
    (measurable_section_of_uncurry hell_meas θ) (hell θ)
  rw [Real.norm_eq_abs, abs_of_nonneg hR.1]
  exact hR.2

/-- For a fixed path, the prefix mean is integrable in the hypothesis under
every probability measure. -/
theorem integrable_prefixSampleMean_parameter
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    {N u : ℕ} (hu_pos : 0 < u) (hu : u ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Z) :
    Integrable (fun θ ↦ prefixSampleMean hu (ell θ) x) posterior := by
  refine Integrable.of_bound
    (measurable_prefixSampleMean_parameter hu hell_meas x).aestronglyMeasurable
    1 (Eventually.of_forall fun θ ↦ ?_)
  have h := prefixSampleMean_mem_Icc_of_bounded hu_pos hu (hell θ) x
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- For a fixed path, the prefix Bessel variance is integrable in the
hypothesis under every probability measure. -/
theorem integrable_prefixBesselVariance_parameter
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    {N u : ℕ} (hu_two : 2 ≤ u) (hu : u ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Z) :
    Integrable (fun θ ↦ prefixBesselVariance hu (ell θ) x) posterior := by
  refine Integrable.of_bound
    (measurable_prefixBesselVariance_parameter
      hu hell_meas x).aestronglyMeasurable
    1 (Eventually.of_forall fun θ ↦ ?_)
  have h := prefixBesselVariance_mem_Icc_of_bounded hu_two hu (hell θ) x
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  linarith [h.2]

/-- At reverse time `N - s`, the joint reverse score is written with the mean
and the Bessel variance of the first `s` observations. -/
theorem reverseJointMeanVarianceScore_sub_eq_prefix {N s : ℕ} (hN : 2 ≤ N)
    (hs : 2 ≤ s) (hsN : s ≤ N) (m : ℕ) (mu : Measure Z) (ell : Z → ℝ)
    (t eta : ℝ) (x : Fin N → Z) :
    reverseJointMeanVarianceScore N hN m mu ell t eta (N - s) x =
      t * (m : ℝ) * ((∫ z, ell z ∂mu) - prefixSampleMean hsN ell x) -
        eta * (m : ℝ) * prefixBesselVariance hsN ell x -
        (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) +
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta *
          variance ell mu := by
  unfold reverseJointMeanVarianceScore
  rw [reverseMeanProcess_sub_eq_prefix hN hs hsN,
    reverseBesselProcess_sub_eq_prefix hN hs hsN]

/-- Under the balance condition the population-variance terms of the score
are nonnegative in total, so the score dominates its empirical part. -/
theorem empiricalPart_le_reverseJointMeanVarianceScore {N s : ℕ}
    (hN : 2 ≤ N) (hs : 2 ≤ s) (hsN : s ≤ N) (m : ℕ) (mu : Measure Z)
    (ell : Z → ℝ) {t eta : ℝ}
    (hbalance :
      (m : ℝ) * (Real.exp t - 1 - t) ≤
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta)
    (x : Fin N → Z) :
    t * (m : ℝ) * ((∫ z, ell z ∂mu) - prefixSampleMean hsN ell x) -
        eta * (m : ℝ) * prefixBesselVariance hsN ell x ≤
      reverseJointMeanVarianceScore N hN m mu ell t eta (N - s) x := by
  have hresidual :
      (m : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) -
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta *
          variance ell mu ≤ 0 :=
    finiteJointMeanVariance_logResidual_nonpos_of_balance
      (variance_nonneg ell mu) hbalance
  rw [reverseJointMeanVarianceScore_sub_eq_prefix hN hs hsN]
  linarith

/-- Solving a scaled gap inequality for the population term. -/
theorem lt_add_div_add_of_scaled_gap_lt {t mR eta A B C K : ℝ}
    (ht : 0 < t) (hmR : 0 < mR)
    (h : t * mR * (A - B) - eta * mR * C < K) :
    A < B + K / (t * mR) + (eta / t) * C := by
  have hden : 0 < t * mR := mul_pos ht hmR
  have hgap : A - B < (K + eta * mR * C) / (t * mR) := by
    rw [lt_div_iff₀ hden]
    linarith
  have hsplit :
      (K + eta * mR * C) / (t * mR) = K / (t * mR) + (eta / t) * C := by
    field_simp
  linarith

/-- **Reverse-epoch empirical-Bernstein PAC-Bayes, general law.**

Let the observations be iid from an arbitrary probability measure and let the
loss be jointly measurable with values in `[0,1]`.  Off the crossing event,
whose mass is at most `delta` by
`reverseJointMeanVarianceBadPaths_mass_le_delta`, every prefix size `s` with
`m ≤ s ≤ N` and every probability posterior that is absolutely continuous with
respect to the prior and has an integrable log-likelihood ratio satisfy a risk
bound with the posterior-averaged prefix mean, the posterior-averaged Bessel
variance and one Kullback-Leibler term.  The posterior may depend on the
sample.

The balance condition absorbs the population-variance term.  The tilt `t` and
the coefficient `eta` are fixed; this is one epoch, not a bound that is uniform
over all sample sizes. -/
theorem reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {t eta delta : ℝ} (ht : 0 < t)
    (hbalance :
      (m : ℝ) * (Real.exp t - 1 - t) ≤
        Real.exp (-t) * finiteJointMeanVarianceKappa m eta)
    (hdelta : 0 < delta) (x : Fin N → Z)
    (hx : x ∉ reverseJointMeanVarianceBadPaths
      prior N hN m mu ell t eta delta)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (ell θ) x ∂posterior) +
        ((InformationTheory.klDiv posterior prior).toReal +
          Real.log (1 / delta)) / (t * (m : ℝ)) +
        (eta / t) * (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) := by
  have hs_two : 2 ≤ s := hm.trans hms
  have hk : N - s ≤ N - m := Nat.sub_le_sub_left hms N
  have hscore := reverseJointMeanVariance_posteriorScore_lt_of_not_mem
    prior posterior hposteriorPrior mu N m hN hell_meas hell hdelta x hx
    (N - s) hk hllr
  have hrisk_int :=
    integrable_populationRisk_parameter posterior mu hell_meas hell
  have hemp_int := integrable_prefixSampleMean_parameter posterior
    (lt_of_lt_of_le (by norm_num) hs_two) hsN hell_meas hell x
  have hvar_int := integrable_prefixBesselVariance_parameter posterior
    hs_two hsN hell_meas hell x
  have hdiff_int : Integrable
      (fun θ ↦ (∫ z, ell θ z ∂mu) - prefixSampleMean hsN (ell θ) x)
      posterior := hrisk_int.sub hemp_int
  have hscore_int := reverseJointMeanVarianceScore_integrable_parameter
    posterior mu N hN m hell_meas hell t eta (N - s) x
  have hbase_le :
      (∫ θ,
          (t * (m : ℝ) *
              ((∫ z, ell θ z ∂mu) - prefixSampleMean hsN (ell θ) x) -
            eta * (m : ℝ) * prefixBesselVariance hsN (ell θ) x)
          ∂posterior) ≤
        ∫ θ, reverseJointMeanVarianceScore N hN m mu (ell θ) t eta (N - s) x
          ∂posterior :=
    integral_mono
      ((hdiff_int.const_mul (t * (m : ℝ))).sub
        (hvar_int.const_mul (eta * (m : ℝ))))
      hscore_int
      (fun θ ↦ empiricalPart_le_reverseJointMeanVarianceScore
        hN hs_two hsN m mu (ell θ) hbalance x)
  have hbase_identity :
      (∫ θ,
          (t * (m : ℝ) *
              ((∫ z, ell θ z ∂mu) - prefixSampleMean hsN (ell θ) x) -
            eta * (m : ℝ) * prefixBesselVariance hsN (ell θ) x)
          ∂posterior) =
        t * (m : ℝ) *
            ((∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) -
              ∫ θ, prefixSampleMean hsN (ell θ) x ∂posterior) -
          eta * (m : ℝ) *
            (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) := by
    rw [integral_sub (hdiff_int.const_mul (t * (m : ℝ)))
        (hvar_int.const_mul (eta * (m : ℝ))),
      integral_const_mul, integral_const_mul,
      integral_sub hrisk_int hemp_int]
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm)
  refine lt_add_div_add_of_scaled_gap_lt ht hmR ?_
  rw [← hbase_identity]
  exact hbase_le.trans_lt hscore

end

end FormalSLT.PACBayes.GeneralObservationReversePACBayes
