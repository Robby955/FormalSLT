/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationTransfer
import FormalSLT.PACBayes.FiniteEmpiricalVarianceMGF
import Mathlib.Probability.Moments.Variance

/-!
# Empirical-variance exponential moments under a general observation law

This module removes the finite-observation restriction from the lower-tail
moment generating function of the Bessel-corrected sample variance.

For an arbitrary probability measure `mu` on an arbitrary measurable space, a
measurable loss `ell` with values in `[0,1]`, a sample size `n ≥ 2` and a
coefficient `eta ≥ 0`,

`E exp(eta * n * (Var - Vhat_n)) ≤ exp(eta^2 * n^2 * Var / (2 * (n - 1)))`,

where `Var` is the variance of `ell` under `mu`, `Vhat_n` is the Bessel sample
variance of `n` iid observations, and the expectation is taken under the
product measure.  This is the coefficient of Tolstikhin and Seldin (2013),
equation (9); the concentration of the sample variance goes back to Maurer and
Pontil (2009).

The inequality is obtained from the finite-observation theorem
`finiteEmpiricalVariance_normalizedLowerTailMGF_le_one` through
`integral_pi_le_one_of_finiteAlphabet`.  The observation law may have atoms, a
density, or neither.
-/

namespace FormalSLT.PACBayes.GeneralObservationVarianceMGF

open MeasureTheory ProbabilityTheory Filter
open FormalSLT.PACBayesKL
open FormalSLT.PACBayesFiniteProductMGF
open FormalSLT.PACBayes.FiniteEmpiricalVariance
open FormalSLT.PACBayes.FiniteEmpiricalVarianceMGF
open FormalSLT.PACBayes.GeneralObservationTransfer
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-- The Bessel sample variance is a continuous function of the sample. -/
theorem continuous_sampleVarianceBessel {n : ℕ} :
    Continuous (fun y : Fin n → ℝ ↦ sampleVarianceBessel y) := by
  unfold sampleVarianceBessel sampleMean
  fun_prop

/-- The Bessel sample variance of measurable losses is a measurable function
of the sample. -/
theorem measurable_sampleVarianceBessel_comp {n : ℕ} {ell : Z → ℝ}
    (hell_meas : Measurable ell) :
    Measurable
      (fun x : Fin n → Z ↦ sampleVarianceBessel (fun k ↦ ell (x k))) :=
  continuous_sampleVarianceBessel.measurable.comp
    (measurable_pi_lambda _ fun k ↦ hell_meas.comp (measurable_pi_apply k))

/-- A measurable `[0,1]`-valued loss is square integrable under a probability
law. -/
theorem memLp_two_of_measurable_bounded (mu : Measure Z)
    [IsProbabilityMeasure mu] {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) : MemLp ell 2 mu :=
  MemLp.of_bound hell_meas.aestronglyMeasurable 1
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hell z).1]
      exact (hell z).2)

/-- Variance of a bounded measurable loss as second moment minus squared
mean. -/
theorem variance_eq_secondMoment_sub_sq (mu : Measure Z)
    [IsProbabilityMeasure mu] {ell : Z → ℝ} (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1) :
    variance ell mu = (∫ z, ell z ^ 2 ∂mu) - (∫ z, ell z ∂mu) ^ 2 := by
  have h := variance_eq_sub (memLp_two_of_measurable_bounded mu hell_meas hell)
  simpa using h

/-- **Normalized lower-tail MGF of the sample variance, general law.**

For iid observations from an arbitrary probability measure and a measurable
`[0,1]`-valued loss, the exponential of the endpoint-scaled variance deficit,
discounted by the deterministic Tolstikhin--Seldin penalty, has expectation at
most one. -/
theorem empiricalVariance_normalizedLowerTailMGF_le_one
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {n : ℕ} (hn : 2 ≤ n)
    (ell : Z → ℝ) (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {eta : ℝ} (heta : 0 ≤ eta) :
    (∫ x, Real.exp
        (eta * (n : ℝ) *
            (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))) -
          eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * variance ell mu /
            (2 * ((n : ℝ) - 1)))
      ∂Measure.pi (fun _ : Fin n ↦ mu)) ≤ 1 := by
  rw [variance_eq_secondMoment_sub_sq mu hell_meas hell]
  have hcont : ∀ s : (Fin n → ℝ) → ℝ, Continuous s →
      Continuous (fun q : ℝ × ℝ × (Fin n → ℝ) ↦
        Real.exp
          (eta * (n : ℝ) * ((q.2.1 - q.1 ^ 2) - s q.2.2) -
            eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * (q.2.1 - q.1 ^ 2) /
              (2 * ((n : ℝ) - 1)))) := by
    intro s hs
    fun_prop
  refine integral_pi_le_one_of_finiteAlphabet
    (fun a b y ↦ Real.exp
      (eta * (n : ℝ) * ((b - a ^ 2) - sampleVarianceBessel y) -
        eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * (b - a ^ 2) /
          (2 * ((n : ℝ) - 1))))
    (hcont _ continuous_sampleVarianceBessel) ?_ mu ell hell_meas hell
  intro F _ p hp v hv
  classical
  have h := finiteEmpiricalVariance_normalizedLowerTailMGF_le_one
    (ι := Unit) hn p hp (fun _ ↦ v) () hv heta
  have hV : finitePopulationVariance p (fun _ : Unit ↦ v) () =
      (∑ a, p a * v a ^ 2) - (∑ a, p a * v a) ^ 2 :=
    finitePopulationVariance_eq_secondMoment_sub_riskSq p hp
      (fun _ : Unit ↦ v) ()
  rw [hV] at h
  exact h

/-- **Lower-tail MGF of the sample variance, general law.**

Source-facing form of
`empiricalVariance_normalizedLowerTailMGF_le_one`, with the coefficient of
Tolstikhin and Seldin (2013), equation (9). -/
theorem empiricalVariance_lowerTailMGF_tolstikhinSeldin
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {n : ℕ} (hn : 2 ≤ n)
    (ell : Z → ℝ) (hell_meas : Measurable ell)
    (hell : ∀ z, ell z ∈ Set.Icc (0 : ℝ) 1)
    {eta : ℝ} (heta : 0 ≤ eta) :
    (∫ x, Real.exp
        (eta * (n : ℝ) *
          (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))))
      ∂Measure.pi (fun _ : Fin n ↦ mu)) ≤
      Real.exp
        (eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * variance ell mu /
          (2 * ((n : ℝ) - 1))) := by
  set c : ℝ := eta ^ (2 : Nat) * (n : ℝ) ^ (2 : Nat) * variance ell mu /
    (2 * ((n : ℝ) - 1)) with hc
  have hnorm := empiricalVariance_normalizedLowerTailMGF_le_one
    mu hn ell hell_meas hell heta
  rw [← hc] at hnorm
  have hsplit :
      (∫ x, Real.exp
          (eta * (n : ℝ) *
              (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))) -
            c) ∂Measure.pi (fun _ : Fin n ↦ mu)) =
        (∫ x, Real.exp
          (eta * (n : ℝ) *
            (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))))
          ∂Measure.pi (fun _ : Fin n ↦ mu)) * Real.exp (-c) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    change Real.exp _ = Real.exp _ * Real.exp (-c)
    rw [← Real.exp_add]
    ring_nf
  rw [hsplit] at hnorm
  have hpos : 0 < Real.exp (-c) := Real.exp_pos _
  calc
    (∫ x, Real.exp
        (eta * (n : ℝ) *
          (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))))
      ∂Measure.pi (fun _ : Fin n ↦ mu)) =
        ((∫ x, Real.exp
          (eta * (n : ℝ) *
            (variance ell mu - sampleVarianceBessel (fun k ↦ ell (x k))))
          ∂Measure.pi (fun _ : Fin n ↦ mu)) * Real.exp (-c)) *
          Real.exp c := by
        rw [mul_assoc, ← Real.exp_add]
        simp
    _ ≤ 1 * Real.exp c :=
        mul_le_mul_of_nonneg_right hnorm (Real.exp_pos c).le
    _ = Real.exp c := one_mul _

end

end FormalSLT.PACBayes.GeneralObservationVarianceMGF
