/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
import FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein

/-!
# A fixed quarter tilt for a finite loss catalog

For bounded iid losses, one event controls all sample sizes from two onward
and every member of a fixed finite catalog. The underlying forward bound
uses the predeclared tilt `1/4`. Its variance coefficient is relaxed to
`1/6` so numerical checks need only rational operations and log bounds.

The event allows selection of a hypothesis and a sample size. Selection
among different tilts or procedures requires its own confidence allocation.
For positive limiting variance, the fixed tilt leaves a nonvanishing term.
-/

namespace FormalSLT.PACBayes.FiniteQuarterTilt

open MeasureTheory ProbabilityTheory
open FormalSLT.AnytimeValid
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayesKL
open FormalSLT.PACBayes.StabilityBridge
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
open FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein

noncomputable section

/-- Upper endpoint for mean loss `m` and Bessel sample variance `v`. -/
def upper (K n : ℕ) (δ m v : ℝ) : ℝ :=
  m + 4 * (Real.log K + Real.log (1 / δ)) / n + (v + (2 + Real.log n) / (4 * n)) / 6

private theorem relax_width {n : ℕ} (hn : 2 ≤ n) (K : ℕ) (δ m v : ℝ) (hv : 0 ≤ v) :
    m + (Real.log K + Real.log (1 / δ)) / ((n : ℝ) * (1 / 4)) +
        forwardEmpiricalBernsteinPsi (1 / 4) / (1 / 4) *
          (v + (2 + Real.log n) / (4 * n)) ≤ upper K n δ m v := by
  have hψ : forwardEmpiricalBernsteinPsi (1 / 4) / (1 / 4) ≤ 1 / 6 := by
    have h := forwardEmpiricalBernsteinPsi_le_quadratic (lam := 1 / 4)
      (by norm_num) (by norm_num)
    linarith
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hv' : 0 ≤ v + (2 + Real.log n) / (4 * n) := by positivity
  have heq : (Real.log K + Real.log (1 / δ)) / ((n : ℝ) * (1 / 4)) =
      4 * (Real.log K + Real.log (1 / δ)) / n := by
    rw [div_mul_eq_div_div]
    ring
  rw [heq, upper]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hψ hv').trans_eq (by ring))

variable {ι Z : Type*} [MeasurableSpace Z]

/-- Under an iid observation law and a fixed catalog of measurable losses in
`[0,1]`, one measurable exceptional set of probability at most `δ` serves
every prefix of length `n ≥ 2` and every hypothesis simultaneously. -/
theorem exists_uniform_event [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (μ : Measure Z) [IsProbabilityMeasure μ]
    (ell : ι → Z → ℝ) (hell_meas : ∀ i, Measurable (ell i))
    (hell : ∀ i z, ell i z ∈ Set.Icc (0 : ℝ) 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ E : Set (ℕ → Z), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ i : ι,
        (∫ z, ell i z ∂μ) < upper (Fintype.card ι) n δ
          (sampleMean (fun k : Fin n ↦ ell i (natSamplePrefix n x k)))
          (sampleVarianceBessel (fun k : Fin n ↦ ell i (natSamplePrefix n x k))) := by
  letI : MeasurableSpace ι := ⊤
  haveI : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have hcard : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hprior : IsFullSupportPMF (fun _ : ι ↦ 1 / (Fintype.card ι : ℝ)) := by
    refine ⟨⟨fun _ ↦ (one_div_pos.mpr hcard).le, ?_⟩, fun _ ↦ one_div_pos.mpr hcard⟩
    simp [hcard.ne']
  have hmeas : Measurable (Function.uncurry ell) :=
    measurable_from_prod_countable_right fun i ↦ hell_meas i
  obtain ⟨E, hm, hp, hE⟩ :=
    exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm
      (Θ := ι) (ell := ell) μ hprior.toIsPMF.toPMF.toMeasure hmeas hell (lam := 1 / 4)
      (by norm_num) (by norm_num) hd
  refine ⟨E, hm, hp, ?_⟩
  intro x hx n hn i
  have hrho := diracPosterior_isPMF i
  have h := hE x hx hrho.toPMF.toMeasure inferInstance
    (toPMF_toMeasure_absolutelyContinuous_of_fullSupport hrho hprior)
    Integrable.of_finite n hn
  rw [integral_toPMF_eq_posteriorAverage hrho,
    integral_toPMF_eq_posteriorAverage hrho,
    integral_toPMF_eq_posteriorAverage hrho,
    toReal_informationTheory_klDiv_toPMF_eq_of_fullSupport hrho hprior,
    diracPosterior_klDiv_eq_neg_log_prior _ i (hprior.pos i)] at h
  have hlog : -Real.log (1 / (Fintype.card ι : ℝ)) = Real.log (Fintype.card ι : ℝ) := by
    rw [one_div, Real.log_inv, neg_neg]
  simp only [posteriorAverage_diracPosterior, hlog] at h
  exact lt_of_lt_of_le h (relax_width hn _ _ _ _ (sampleVarianceBessel_nonneg hn _))

end

end FormalSLT.PACBayes.FiniteQuarterTilt
