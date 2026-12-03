/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

/-!
# The finite-observation theorem as a special case of the general one

`exists_generalInfiniteEmpiricalBernstein_event` holds for an arbitrary
observation law.  This module derives from it the statement of
`exists_continuousInfiniteEmpiricalBernstein_event`, the all-sample-size bound
for a finite observation type, without using that theorem's proof.

Three facts connect the two statements.

* On a countable observation type with measurable singletons, a loss that is
  measurable in the hypothesis for each observation is jointly measurable.
* The integral of the loss against the measure of a mass function is the
  finite population risk.
* The sample mean and the Bessel sample variance of the losses are the finite
  empirical risk and the finite empirical variance.
-/

namespace FormalSLT.PACBayes.GeneralObservationFiniteReduction

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL
open FormalSLT.PACBayesFiniteProductMGF
open FormalSLT.PACBayes.FiniteEmpiricalVariance
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

noncomputable section

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

/-- On a countable observation type with measurable singletons, measurability
in the hypothesis for each observation gives joint measurability. -/
theorem measurable_uncurry_of_countable_observation
    [Countable Z] [MeasurableSingletonClass Z] {ell : Θ → Z → ℝ}
    (hell_meas : ∀ z, StronglyMeasurable (fun θ ↦ ell θ z)) :
    Measurable (Function.uncurry ell) :=
  measurable_from_prod_countable_left fun z ↦ (hell_meas z).measurable

omit [MeasurableSpace Θ] in
/-- The integral of the loss against the measure of a mass function is the
finite population risk. -/
theorem integral_toPMF_eq_finitePopulationRisk
    [Fintype Z] [MeasurableSingletonClass Z]
    {p : Z → ℝ} (hp : IsPMF p) (ell : Θ → Z → ℝ) (θ : Θ) :
    (∫ z, ell θ z ∂hp.toPMF.toMeasure) = finitePopulationRisk p ell θ := by
  rw [hp.integral_toPMF_eq_sum]
  rfl

omit [MeasurableSpace Θ] [MeasurableSpace Z] in
/-- The sample mean of the losses is the finite empirical risk. -/
theorem sampleMean_eq_finiteEmpiricalRisk {n : ℕ}
    (ell : Θ → Z → ℝ) (θ : Θ) (S : Fin n → Z) :
    sampleMean (fun k : Fin n ↦ ell θ (S k)) = finiteEmpiricalRisk ell θ S := by
  simp only [sampleMean, finiteEmpiricalRisk, div_eq_inv_mul]

/-- **The finite-observation theorem from the general one.**

The statement is that of `exists_continuousInfiniteEmpiricalBernstein_event`.
The proof applies `exists_generalInfiniteEmpiricalBernstein_event` to the
measure of the mass function `p`. -/
theorem exists_continuousInfiniteEmpiricalBernstein_event_of_general
    [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z]
    (p : Z → ℝ) (hp : IsPMF p)
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (ell : Θ → Z → ℝ)
    (hell_meas : ∀ z, StronglyMeasurable (fun θ ↦ ell θ z))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ hp.toPMF.toMeasure) E ≤
        ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ posterior : Measure Θ, IsProbabilityMeasure posterior →
          posterior ≪ prior →
          Integrable (llr posterior prior) posterior →
          (∫ θ, finitePopulationRisk p ell θ ∂posterior) <
            (∫ θ, finiteEmpiricalRisk ell θ (natSamplePrefix n x)
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                ((∫ θ, finiteEmpiricalVariance ell θ (natSamplePrefix n x)
                  ∂posterior) *
                  continuousInfiniteEmpiricalBernsteinComplexity
                    n delta prior posterior / (n : ℝ)) +
              5 * continuousInfiniteEmpiricalBernsteinComplexity
                n delta prior posterior / (n : ℝ) := by
  obtain ⟨E, hE, hmass, hbound⟩ :=
    exists_generalInfiniteEmpiricalBernstein_event
      hp.toPMF.toMeasure prior
      (measurable_uncurry_of_countable_observation hell_meas) hell
      hdelta hdelta_one
  refine ⟨E, hE, hmass, ?_⟩
  intro x hx n hn posterior hposteriorProb hposteriorPrior hllr
  have h := hbound x hx n hn posterior hposteriorProb hposteriorPrior hllr
  simp only [integral_toPMF_eq_finitePopulationRisk hp ell,
    sampleMean_eq_finiteEmpiricalRisk ell] at h
  exact h

end

end FormalSLT.PACBayes.GeneralObservationFiniteReduction
