/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.InfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.FinitePMFBridge
import FormalSLT.PACBayes.StabilityBridge

/-!
# Finite hypothesis classes under a general observation law

`exists_generalInfiniteEmpiricalBernstein_event` takes the prior and the
posterior as measures on the hypothesis space.  For a finite hypothesis class
this module restates it with finite sums.  The prior is a full-support mass
function, a posterior is any mass function, and the Kullback-Leibler term is
the finite sum `klDiv rho prior`.  The observations are iid draws from an
arbitrary probability measure on an arbitrary measurable space, and each
hypothesis has a measurable loss with values in `[0,1]`.

* `exists_finiteHypothesisEmpiricalBernstein_event`: one event of mass at most
  `delta` serves every sample size `n ≥ 2` and every posterior mass function.
* `exists_selectedHypothesisEmpiricalBernstein_event`: the same event bounds
  the risk of every single hypothesis at every sample size, so a hypothesis
  may be selected after looking at the data.  A hypothesis `i` pays
  `-log (prior i)`.
* `exists_uniformSelectedHypothesisEmpiricalBernstein_event`: under the
  uniform prior the selection cost is the logarithm of the number of
  hypotheses.

The statement for a finite observation type is
`InfiniteEmpiricalBernsteinStitch.exists_infiniteEmpiricalBernstein_event`.
The complexity term `infiniteEmpiricalBernsteinComplexity` is the same.
-/

namespace FormalSLT.PACBayes.GeneralObservationFiniteHypothesis

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL
open FormalSLT.PACBayes.StabilityBridge
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.InfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

noncomputable section

variable {ι Z : Type*} [MeasurableSpace Z]

/-! ### Measure and finite-sum forms of the complexity term -/

/-- For mass functions on a finite type, the complexity term of the measure
form is the complexity term of the finite form. -/
theorem continuousComplexity_toPMF_eq
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {prior rho : ι → ℝ} (hprior : IsFullSupportPMF prior) (hrho : IsPMF rho)
    (n : ℕ) (delta : ℝ) :
    continuousInfiniteEmpiricalBernsteinComplexity n delta
        hprior.toIsPMF.toPMF.toMeasure hrho.toPMF.toMeasure =
      infiniteEmpiricalBernsteinComplexity n delta prior rho := by
  unfold continuousInfiniteEmpiricalBernsteinComplexity
    infiniteEmpiricalBernsteinComplexity
  rw [toReal_informationTheory_klDiv_toPMF_eq_of_fullSupport hrho hprior]

/-! ### Every posterior mass function -/

/-- **All-sample-size empirical-Bernstein PAC-Bayes for a finite hypothesis
class under a general observation law.**

Let `mu` be a probability measure on `Z`, `prior` a full-support mass function
on a finite type `ι`, and `ell i` a measurable loss with values in `[0,1]` for
each `i`.  For `0 < delta < 1` one measurable set of infinite iid paths has
mass at most `delta`, and off it every `n ≥ 2` and every posterior mass
function `rho` satisfy

`R < Rhat_n + (5/2) sqrt(Vhat_n * L_n / n) + 5 L_n / n`,

where `R`, `Rhat_n` and `Vhat_n` are the `rho`-averages of the population
risk, of the mean of the first `n` losses and of their Bessel variance, and
`L_n = klDiv rho prior + log(r (r+1)^2 / delta)` with `r = Nat.log 2 n`. -/
theorem exists_finiteHypothesisEmpiricalBernstein_event
    [Fintype ι]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {prior : ι → ℝ} (hprior : IsFullSupportPMF prior)
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ rho : ι → ℝ, IsPMF rho →
          posteriorAverage rho (fun i ↦ ∫ z, ell i z ∂mu) <
            posteriorAverage rho
                (fun i ↦ sampleMean
                  (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) +
              (5 / 2 : ℝ) * Real.sqrt
                (posteriorAverage rho
                    (fun i ↦ sampleVarianceBessel
                      (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) *
                  infiniteEmpiricalBernsteinComplexity n delta prior rho /
                  (n : ℝ)) +
              5 * infiniteEmpiricalBernsteinComplexity n delta prior rho /
                (n : ℝ) := by
  classical
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let priorMeasure : Measure ι := hprior.toIsPMF.toPMF.toMeasure
  haveI : IsProbabilityMeasure priorMeasure := by
    unfold priorMeasure
    infer_instance
  have hmeas : Measurable (Function.uncurry ell) :=
    measurable_from_prod_countable_right fun i ↦ hell_meas i
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_generalInfiniteEmpiricalBernstein_event
      mu priorMeasure hmeas hell hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn rho hrho
  let posteriorMeasure : Measure ι := hrho.toPMF.toMeasure
  have hposteriorProbability : IsProbabilityMeasure posteriorMeasure := by
    unfold posteriorMeasure
    infer_instance
  have hposteriorPrior : posteriorMeasure ≪ priorMeasure := by
    unfold posteriorMeasure priorMeasure
    exact toPMF_toMeasure_absolutelyContinuous_of_fullSupport hrho hprior
  have hllr : Integrable (llr posteriorMeasure priorMeasure) posteriorMeasure :=
    Integrable.of_finite
  have hbound := hE x hx n hn posteriorMeasure hposteriorProbability
    hposteriorPrior hllr
  unfold posteriorMeasure priorMeasure at hbound
  rw [integral_toPMF_eq_posteriorAverage hrho,
    integral_toPMF_eq_posteriorAverage hrho,
    integral_toPMF_eq_posteriorAverage hrho,
    continuousComplexity_toPMF_eq hprior hrho n delta] at hbound
  exact hbound

/-! ### One hypothesis selected after looking at the data -/

/-- A point posterior averages a quantity to its value at the point.  This is
`StabilityBridge.posteriorAverage_dirac` for `PACBayesKL.posteriorAverage`. -/
theorem posteriorAverage_diracPosterior [Fintype ι] [DecidableEq ι]
    (i : ι) (g : ι → ℝ) :
    posteriorAverage (diracPosterior i) g = g i :=
  posteriorAverage_dirac i g

/-- The complexity term of a point posterior: the hypothesis `i` pays
`-log (prior i)`. -/
theorem infiniteEmpiricalBernsteinComplexity_dirac
    [Fintype ι] [DecidableEq ι]
    {prior : ι → ℝ} (hprior : IsFullSupportPMF prior) (i : ι)
    (n : ℕ) (delta : ℝ) :
    infiniteEmpiricalBernsteinComplexity n delta prior (diracPosterior i) =
      -Real.log (prior i) +
        Real.log
          ((((Nat.log 2 n : ℕ) : ℝ) *
              (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta) := by
  unfold infiniteEmpiricalBernsteinComplexity
  rw [diracPosterior_klDiv_eq_neg_log_prior prior i (hprior.pos i)]

/-- **Risk of a hypothesis selected after looking at the data.**

One measurable set of infinite iid paths has mass at most `delta`.  Off it,
every hypothesis `i` and every sample size `n ≥ 2` satisfy the
empirical-Bernstein bound with complexity
`-log (prior i) + log(r (r+1)^2 / delta)`, `r = Nat.log 2 n`.  The bound is
simultaneous over the hypotheses, so `i` may depend on the path and on `n`. -/
theorem exists_selectedHypothesisEmpiricalBernstein_event
    [Fintype ι] [DecidableEq ι]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    {prior : ι → ℝ} (hprior : IsFullSupportPMF prior)
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ i : ι,
        (∫ z, ell i z ∂mu) <
          sampleMean (fun k : Fin n ↦ ell i (natSamplePrefix n x k)) +
            (5 / 2 : ℝ) * Real.sqrt
              (sampleVarianceBessel
                  (fun k : Fin n ↦ ell i (natSamplePrefix n x k)) *
                (-Real.log (prior i) +
                  Real.log
                    ((((Nat.log 2 n : ℕ) : ℝ) *
                        (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
                (n : ℝ)) +
            5 * (-Real.log (prior i) +
              Real.log
                ((((Nat.log 2 n : ℕ) : ℝ) *
                    (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
              (n : ℝ) := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_finiteHypothesisEmpiricalBernstein_event
      mu hprior ell hell_meas hell hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn i
  have hbound := hE x hx n hn (diracPosterior i) (diracPosterior_isPMF i)
  simp only [posteriorAverage_diracPosterior] at hbound
  rw [infiniteEmpiricalBernsteinComplexity_dirac hprior i n delta] at hbound
  exact hbound

/-- **Selection among finitely many hypotheses under the uniform prior.**

With `K` hypotheses and the uniform prior, the selected hypothesis pays
`log K`. -/
theorem exists_uniformSelectedHypothesisEmpiricalBernstein_event
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ i : ι,
        (∫ z, ell i z ∂mu) <
          sampleMean (fun k : Fin n ↦ ell i (natSamplePrefix n x k)) +
            (5 / 2 : ℝ) * Real.sqrt
              (sampleVarianceBessel
                  (fun k : Fin n ↦ ell i (natSamplePrefix n x k)) *
                (Real.log (Fintype.card ι : ℝ) +
                  Real.log
                    ((((Nat.log 2 n : ℕ) : ℝ) *
                        (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
                (n : ℝ)) +
            5 * (Real.log (Fintype.card ι : ℝ) +
              Real.log
                ((((Nat.log 2 n : ℕ) : ℝ) *
                    (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
              (n : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hprior : IsFullSupportPMF (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) := by
    refine ⟨⟨fun _ ↦ (one_div_pos.mpr hcard).le, ?_⟩, fun _ ↦ one_div_pos.mpr hcard⟩
    simp [hcard.ne']
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_selectedHypothesisEmpiricalBernstein_event
      mu hprior ell hell_meas hell hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn i
  have hbound := hE x hx n hn i
  have hlog : -Real.log (1 / (Fintype.card ι : ℝ)) =
      Real.log (Fintype.card ι : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlog] at hbound
  exact hbound

end

end FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
