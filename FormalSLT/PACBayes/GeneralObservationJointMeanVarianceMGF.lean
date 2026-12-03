/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationVarianceMGF
import FormalSLT.PACBayes.FiniteJointMeanVariancePACBayes

/-!
# The joint mean and empirical-variance score under a general observation law

`FiniteJointMeanVariancePACBayes` proves that the normalized joint score

`t n (R - Rhat_n) - eta n Vhat_n - n log(1 + (e^t - 1 - t) Var)
  + e^(-t) kappa(n, eta) Var`

has exponential moment at most one when the observation type is finite.  This
module proves the same bound for iid observations from an arbitrary
probability measure and a measurable `[0,1]`-valued loss.

The proof is one application of `integral_pi_le_one_of_finiteAlphabet`.  The
score is a continuous function of the first two moments and of the observed
loss values once the population variance is clamped at zero, and the clamp is
inactive at every genuine pair of moments.

This is a fixed-sample-size bound for one loss function.  It does not mix
hypotheses and does not state a PAC-Bayes bound.
-/

namespace FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open FormalSLT.PACBayesKL
open FormalSLT.PACBayesFiniteProductMGF
open FormalSLT.PACBayes.FiniteEmpiricalVariance
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.FiniteJointMeanVariancePACBayes
open FormalSLT.PACBayes.GeneralObservationTransfer
open FormalSLT.PACBayes.GeneralObservationVarianceMGF
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-- The sample mean is a continuous function of the sample. -/
theorem continuous_sampleMean {n : ℕ} :
    Continuous (fun y : Fin n → ℝ ↦ sampleMean y) := by
  unfold sampleMean
  fun_prop

/-- Normalized joint mean and empirical-variance score of one loss function
under a general observation law.  For a finite observation type this is
`finiteJointMeanVarianceScore`. -/
def jointMeanVarianceScore (n : ℕ) (mu : Measure Z) (ell : Z → ℝ)
    (t eta : ℝ) (x : Fin n → Z) : ℝ :=
  t * (n : ℝ) * ((∫ z, ell z ∂mu) - sampleMean (fun k ↦ ell (x k))) -
    eta * (n : ℝ) * sampleVarianceBessel (fun k ↦ ell (x k)) -
    (n : ℝ) * Real.log (1 + (Real.exp t - 1 - t) * variance ell mu) +
    Real.exp (-t) * finiteJointMeanVarianceKappa n eta * variance ell mu

/-- **Joint mean and empirical-variance moment bound, general law.**

For iid observations from an arbitrary probability measure and a measurable
`[0,1]`-valued loss, the exponential of the normalized joint score has
expectation at most one, for every sample size `n ≥ 2`, every `t ≥ 0` and
every `eta ≥ 0` in the range where the variance coefficient is nonnegative. -/
theorem jointMeanVarianceScore_expectation_le_one
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {n : ℕ} {t eta : ℝ} (hn : 2 ≤ n)
    (ell : Z → ℝ) (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    (ht : 0 ≤ t) (heta : 0 ≤ eta)
    (hkappa : 0 ≤ finiteJointMeanVarianceKappa n eta) :
    (∫ x, Real.exp (jointMeanVarianceScore n mu ell t eta x)
      ∂Measure.pi (fun _ : Fin n ↦ mu)) ≤ 1 := by
  unfold jointMeanVarianceScore
  have hvar_nn : 0 ≤ (∫ z, ell z ^ 2 ∂mu) - (∫ z, ell z ∂mu) ^ 2 := by
    rw [← variance_eq_secondMoment_sub_sq mu hell_meas hell]
    exact variance_nonneg ell mu
  rw [variance_eq_secondMoment_sub_sq mu hell_meas hell,
    ← max_eq_left hvar_nn]
  have hc : 0 ≤ Real.exp t - 1 - t := by
    have h := Real.add_one_le_exp t
    linarith
  have hM : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦ sampleMean q.2.2) :=
    continuous_sampleMean.comp (continuous_snd.comp continuous_snd)
  have hV : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦ sampleVarianceBessel q.2.2) :=
    continuous_sampleVarianceBessel.comp (continuous_snd.comp continuous_snd)
  have hclamp : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦ max (q.2.1 - q.1 ^ 2) 0) :=
    Continuous.max (by fun_prop) continuous_const
  have hlog : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        Real.log (1 + (Real.exp t - 1 - t) * max (q.2.1 - q.1 ^ 2) 0)) := by
    refine Continuous.log (continuous_const.add (continuous_const.mul hclamp))
      (fun q ↦ ?_)
    have hprod : 0 ≤ (Real.exp t - 1 - t) * max (q.2.1 - q.1 ^ 2) 0 :=
      mul_nonneg hc (le_max_right _ _)
    exact ne_of_gt (by linarith)
  have h1 : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        t * (n : ℝ) * (q.1 - sampleMean q.2.2)) :=
    continuous_const.mul (continuous_fst.sub hM)
  have h2 : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        eta * (n : ℝ) * sampleVarianceBessel q.2.2) :=
    continuous_const.mul hV
  have h3 : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        (n : ℝ) * Real.log
          (1 + (Real.exp t - 1 - t) * max (q.2.1 - q.1 ^ 2) 0)) :=
    continuous_const.mul hlog
  have h4 : Continuous
      (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        Real.exp (-t) * finiteJointMeanVarianceKappa n eta *
          max (q.2.1 - q.1 ^ 2) 0) :=
    continuous_const.mul hclamp
  refine integral_pi_le_one_of_finiteAlphabet
    (fun a b y ↦ Real.exp
      (t * (n : ℝ) * (a - sampleMean y) -
        eta * (n : ℝ) * sampleVarianceBessel y -
        (n : ℝ) * Real.log
          (1 + (Real.exp t - 1 - t) * max (b - a ^ 2) 0) +
        Real.exp (-t) * finiteJointMeanVarianceKappa n eta *
          max (b - a ^ 2) 0))
    (Real.continuous_exp.comp (((h1.sub h2).sub h3).add h4)) ?_
    mu ell hell_meas hell
  intro F _ p hp v hv
  classical
  have h := finiteJointMeanVarianceScore_expectation_le_one (ι := Unit)
    hn p hp (fun _ ↦ v) () hv ht heta hkappa
  have hrisk : ∀ S : Fin n → F,
      finiteEmpiricalRisk (fun _ : Unit ↦ v) () S =
        sampleMean (fun k ↦ v (S k)) := by
    intro S
    unfold finiteEmpiricalRisk sampleMean
    rw [inv_mul_eq_div]
  have hpop : finitePopulationVariance p (fun _ : Unit ↦ v) () =
      (∑ a, p a * v a ^ 2) - (∑ a, p a * v a) ^ 2 :=
    finitePopulationVariance_eq_secondMoment_sub_riskSq p hp
      (fun _ : Unit ↦ v) ()
  have hpop_nn : 0 ≤ (∑ a, p a * v a ^ 2) - (∑ a, p a * v a) ^ 2 := by
    rw [← hpop]
    exact finitePopulationVariance_nonneg p hp _ _
  simp only [finiteJointMeanVarianceScore, hrisk, finiteEmpiricalVariance,
    finitePopulationRisk, hpop] at h
  rw [max_eq_left hpop_nn]
  exact h

end

end FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF
