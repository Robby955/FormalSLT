/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
import FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein

/-!
# Exact fixed tilt for a finite loss catalog

The prior and tilt are fixed before observation. For bounded iid losses, the
same event controls all posteriors at every prefix of length at least two.
The finite form retains both the posterior KL term and the exact coefficient
`forwardEmpiricalBernsteinPsi lam / lam`. Choosing among different tilts after
observation needs an additional argument.
-/

namespace FormalSLT.PACBayes.FiniteTilt

open MeasureTheory
open FormalSLT.AnytimeValid
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL
open FormalSLT.PACBayes.StabilityBridge
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
open FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein

noncomputable section

variable {ι Z : Type*} [MeasurableSpace Z]

/-- One exceptional set for all posterior mass functions. The variance term
averages the individual Bessel variances under the posterior. -/
theorem exists_posterior_event [Fintype ι]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1)
    {prior : ι → ℝ} (hprior : IsFullSupportPMF prior)
    {lam : ℝ} (hl : 0 < lam) (hu : lam < 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ ρ : ι → ℝ, IsPMF ρ →
        posteriorAverage ρ (fun i ↦ ∫ z, ell i z ∂μ) <
          posteriorAverage ρ (fun i ↦
            sampleMean (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) +
          (klDiv ρ prior + Real.log (1 / δ)) / ((n : ℝ) * lam) +
          forwardEmpiricalBernsteinPsi lam / lam *
            (posteriorAverage ρ (fun i ↦
              sampleVarianceBessel (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) +
              (2 + Real.log n) / (4 * (n : ℝ))) := by
  classical
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hmeas : Measurable (Function.uncurry ell) :=
    measurable_from_prod_countable_right fun i ↦ hell_meas i
  obtain ⟨E, hm, hp, hE⟩ :=
    exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm
      μ hprior.toIsPMF.toPMF.toMeasure hmeas hell hl hu hd
  refine ⟨E, hm, hp, ?_⟩
  intro x hx n hn ρ hρ
  have h := hE x hx hρ.toPMF.toMeasure inferInstance
    (toPMF_toMeasure_absolutelyContinuous_of_fullSupport hρ hprior)
    Integrable.of_finite n hn
  rw [integral_toPMF_eq_posteriorAverage hρ,
    integral_toPMF_eq_posteriorAverage hρ,
    integral_toPMF_eq_posteriorAverage hρ,
    toReal_informationTheory_klDiv_toPMF_eq_of_fullSupport hρ hprior] at h
  exact h

/-- Upper endpoint under a uniform prior for a point posterior. -/
def upper (lam : ℝ) (K n : ℕ) (δ m v : ℝ) : ℝ :=
  m + (Real.log K + Real.log (1 / δ)) / ((n : ℝ) * lam) +
    forwardEmpiricalBernsteinPsi lam / lam * (v + (2 + Real.log n) / (4 * (n : ℝ)))

/-- The same event protects every data-selected hypothesis at every prefix. -/
theorem exists_uniform_event [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1)
    {lam : ℝ} (hl : 0 < lam) (hu : lam < 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ i : ι,
        (∫ z, ell i z ∂μ) < upper lam (Fintype.card ι) n δ
          (sampleMean (fun k : Fin n ↦ ell i (natSamplePrefix n x k)))
          (sampleVarianceBessel (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) := by
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprior : IsFullSupportPMF (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) := by
    refine ⟨⟨fun _ ↦ (one_div_pos.mpr hcard).le, ?_⟩, fun _ ↦ one_div_pos.mpr hcard⟩
    simp [hcard.ne']
  obtain ⟨E, hm, hp, hE⟩ := exists_posterior_event μ ell hell_meas hell hprior hl hu hd
  refine ⟨E, hm, hp, ?_⟩
  intro x hx n hn i
  have h := hE x hx n hn _ (diracPosterior_isPMF i)
  rw [diracPosterior_klDiv_eq_neg_log_prior _ i (hprior.pos i)] at h
  simpa only [upper, posteriorAverage_diracPosterior, one_div, Real.log_inv, neg_neg] using h

end

end FormalSLT.PACBayes.FiniteTilt
