/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.FiniteProductMeasureBridge
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Transfer of finite-alphabet moment bounds to a general observation law

Several fixed-hypothesis bounds in this library are proved for a finite
observation type with an explicit mass function.  Their integrands depend on
the observation law only through the first two moments of a `[0,1]`-valued
loss and on the sample only through the observed loss values, and they are
continuous in those arguments.

This module proves that every such bound with a continuous integrand holds for
an arbitrary probability measure on an arbitrary measurable space.  The
argument has two steps.

* A measurable map into a finite type pushes an iid product law forward to an
  explicit finite product sum (`integral_pi_comp_eq_finiteProductSum`).
* A measurable `[0,1]`-valued loss is a pointwise limit of `[0,1]`-valued
  simple functions.  Each simple function factors through its finite range, so
  the finite bound applies, and dominated convergence passes to the limit
  (`integral_pi_le_one_of_finiteAlphabet`).

No independence structure is reproved here: the finite theorems supply the
inequality and this module only changes the observation law.
-/

namespace FormalSLT.PACBayes.GeneralObservationTransfer

open Finset BigOperators MeasureTheory Filter Topology
open scoped ENNReal
open FormalSLT.PACBayesKL
open FormalSLT.PACBayesFiniteProductMGF
open FormalSLT.PACBayes.FiniteProductMeasureBridge

noncomputable section

variable {Z : Type*} [MeasurableSpace Z]

/-! ### Pushing an iid law forward to a finite type -/

section FinitePushforward

variable {F : Type*} [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]

/-- Mass function of the image law `mu.map G` on a finite type. -/
def pushforwardMass (mu : Measure Z) (G : Z → F) (a : F) : ℝ :=
  mu.real (G ⁻¹' {a})

/-- The image of a probability law under a measurable map into a finite type
has a genuine probability mass function. -/
theorem pushforwardMass_isPMF (mu : Measure Z) [IsProbabilityMeasure mu]
    {G : Z → F} (hG : Measurable G) : IsPMF (pushforwardMass mu G) := by
  refine ⟨fun a ↦ measureReal_nonneg, ?_⟩
  haveI : IsProbabilityMeasure (mu.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hsum : ∑ a : F, (mu.map G) {a} = 1 := by
    rw [sum_measure_singleton]
    simp
  have hsum' : ∑ a : F, mu (G ⁻¹' {a}) = 1 := by
    simpa [Measure.map_apply hG (measurableSet_singleton _)] using hsum
  unfold pushforwardMass
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top mu _), hsum']
  simp

/-- The measure associated with `pushforwardMass` is the image law. -/
theorem pushforwardMass_toMeasure (mu : Measure Z) [IsProbabilityMeasure mu]
    {G : Z → F} (hG : Measurable G) :
    (pushforwardMass_isPMF mu hG).toPMF.toMeasure = mu.map G := by
  apply Measure.ext_of_singleton
  intro a
  rw [PMF.toMeasure_apply_singleton _ a (MeasurableSet.singleton a),
    IsPMF.toPMF_apply, Measure.map_apply hG (MeasurableSet.singleton a)]
  unfold pushforwardMass
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top mu _)]

/-- A one-coordinate expectation of a finitely valued statistic is a finite
weighted sum. -/
theorem integral_comp_eq_pushforwardSum (mu : Measure Z)
    [IsProbabilityMeasure mu] {G : Z → F} (hG : Measurable G) (h : F → ℝ) :
    (∫ z, h (G z) ∂mu) = ∑ a : F, pushforwardMass mu G a * h a := by
  have hp := pushforwardMass_isPMF mu hG
  rw [← hp.integral_toPMF_eq_sum h, pushforwardMass_toMeasure mu hG,
    integral_map hG.aemeasurable (measurable_of_finite h).aestronglyMeasurable]

/-- An iid product expectation of a statistic of finitely valued coordinates
is the explicit finite product sum for the image mass function. -/
theorem integral_pi_comp_eq_finiteProductSum (mu : Measure Z)
    [IsProbabilityMeasure mu] {G : Z → F} (hG : Measurable G)
    {n : ℕ} (Ψ : (Fin n → F) → ℝ) :
    (∫ x, Ψ (fun k ↦ G (x k)) ∂Measure.pi (fun _ : Fin n ↦ mu)) =
      ∑ S : Fin n → F,
        finiteProductSampleWeight (pushforwardMass mu G) S * Ψ S := by
  have hp := pushforwardMass_isPMF mu hG
  haveI : IsProbabilityMeasure (mu.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).mpr inferInstance
  have hmap :
      (Measure.pi (fun _ : Fin n ↦ mu)).map (fun x k ↦ G (x k)) =
        Measure.pi (fun _ : Fin n ↦ mu.map G) :=
    Measure.pi_map_pi (fun _ ↦ hG.aemeasurable)
  have hmeas : Measurable (fun (x : Fin n → Z) (k : Fin n) ↦ G (x k)) :=
    measurable_pi_iff.mpr fun k ↦ hG.comp (measurable_pi_apply k)
  rw [← integral_productMeasure_eq_finiteProductSum hp Ψ,
    pushforwardMass_toMeasure mu hG, ← hmap,
    integral_map hmeas.aemeasurable
      (measurable_of_finite Ψ).aestronglyMeasurable]

end FinitePushforward

/-! ### Moments of a bounded loss -/

/-- The mean of a `[0,1]`-valued measurable function under a probability law
lies in `[0,1]`. -/
theorem integral_mem_Icc_of_mem_Icc (mu : Measure Z) [IsProbabilityMeasure mu]
    {f : Z → ℝ} (hf : Measurable f) (hf01 : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ z, f z ∂mu) ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable f mu :=
    Integrable.of_bound hf.aestronglyMeasurable 1
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf01 z).1]
        exact (hf01 z).2)
  refine ⟨integral_nonneg fun z ↦ (hf01 z).1, ?_⟩
  calc
    (∫ z, f z ∂mu) ≤ ∫ _z, (1 : ℝ) ∂mu :=
      integral_mono hint (integrable_const 1) fun z ↦ (hf01 z).2
    _ = 1 := by simp

/-- Squares of `[0,1]` values stay in `[0,1]`. -/
theorem sq_mem_Icc_of_mem_Icc {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    y ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg y, by nlinarith [hy.1, hy.2]⟩

/-! ### The transfer theorem -/

/-- **Finite-alphabet transfer.**

Let `Φ mean secondMoment values` be continuous.  Suppose that for every finite
observation type, every mass function `p` on it and every `[0,1]`-valued loss
`v`, the iid product expectation of `Φ` evaluated at the first two moments of
`v` and at the observed loss values is at most one.  Then the same bound holds
for every probability measure `mu` on every measurable space and every
measurable `[0,1]`-valued loss `f`. -/
theorem integral_pi_le_one_of_finiteAlphabet
    {n : ℕ} (Φ : ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hΦ : Continuous (fun q : ℝ × ℝ × (Fin n → ℝ) ↦ Φ q.1 q.2.1 q.2.2))
    (hfinite : ∀ (F : Type) [Fintype F] (p : F → ℝ), IsPMF p →
      ∀ v : F → ℝ, (∀ a, v a ∈ Set.Icc (0 : ℝ) 1) →
        (∑ S : Fin n → F, finiteProductSampleWeight p S *
          Φ (∑ a, p a * v a) (∑ a, p a * v a ^ 2) (fun k ↦ v (S k))) ≤ 1)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (f : Z → ℝ) (hf : Measurable f) (hf01 : ∀ z, f z ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, Φ (∫ z, f z ∂mu) (∫ z, f z ^ 2 ∂mu) (fun k ↦ f (x k))
      ∂Measure.pi (fun _ : Fin n ↦ mu)) ≤ 1 := by
  classical
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  let g : ℕ → SimpleFunc Z ℝ := fun j ↦
    SimpleFunc.approxOn f hf (Set.Icc (0 : ℝ) 1) 0 h0 j
  have hg01 : ∀ j z, g j z ∈ Set.Icc (0 : ℝ) 1 := fun j z ↦
    SimpleFunc.approxOn_mem hf h0 j z
  have hg_tendsto : ∀ z, Tendsto (fun j ↦ g j z) atTop (𝓝 (f z)) := fun z ↦
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure (hf01 z))
  have hgsq01 : ∀ j z, g j z ^ 2 ∈ Set.Icc (0 : ℝ) 1 := fun j z ↦
    sq_mem_Icc_of_mem_Icc (hg01 j z)
  -- The first two moments of the approximants converge.
  have hmean : Tendsto (fun j ↦ ∫ z, g j z ∂mu) atTop (𝓝 (∫ z, f z ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ (g j).measurable.aestronglyMeasurable) (integrable_const _)
      (fun j ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall hg_tendsto)
    rw [Real.norm_eq_abs, abs_of_nonneg (hg01 j z).1]
    exact (hg01 j z).2
  have hsecond : Tendsto (fun j ↦ ∫ z, g j z ^ 2 ∂mu) atTop
      (𝓝 (∫ z, f z ^ 2 ∂mu)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun j ↦ ((g j).measurable.pow_const 2).aestronglyMeasurable)
      (integrable_const _)
      (fun j ↦ Eventually.of_forall fun z ↦ ?_)
      (Eventually.of_forall fun z ↦ (hg_tendsto z).pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (hgsq01 j z).1]
    exact (hgsq01 j z).2
  -- Each approximant factors through its finite range, so the finite bound
  -- applies exactly.
  have hstage : ∀ j,
      (∫ x, Φ (∫ z, g j z ∂mu) (∫ z, g j z ^ 2 ∂mu) (fun k ↦ g j (x k))
        ∂Measure.pi (fun _ : Fin n ↦ mu)) ≤ 1 := by
    intro j
    let F : Type := ↥(g j).range
    let G : Z → F := fun z ↦ ⟨g j z, SimpleFunc.mem_range_self (g j) z⟩
    have hG : Measurable G := (g j).measurable.subtype_mk
    let v : F → ℝ := Subtype.val
    have hv : ∀ a, v a ∈ Set.Icc (0 : ℝ) 1 := by
      rintro ⟨y, hy⟩
      obtain ⟨z, rfl⟩ := SimpleFunc.mem_range.mp hy
      exact hg01 j z
    have hfin := hfinite F (pushforwardMass mu G)
      (pushforwardMass_isPMF mu hG) v hv
    have h1 : (∑ a : F, pushforwardMass mu G a * v a) = ∫ z, g j z ∂mu :=
      (integral_comp_eq_pushforwardSum mu hG v).symm
    have h2 : (∑ a : F, pushforwardMass mu G a * v a ^ 2) =
        ∫ z, g j z ^ 2 ∂mu :=
      (integral_comp_eq_pushforwardSum mu hG (fun a ↦ v a ^ 2)).symm
    rw [h1, h2] at hfin
    have h3 := integral_pi_comp_eq_finiteProductSum mu hG (n := n)
      (fun S ↦ Φ (∫ z, g j z ∂mu) (∫ z, g j z ^ 2 ∂mu) (fun k ↦ v (S k)))
    exact h3.trans_le hfin
  -- A uniform bound for `Φ` on the compact moment/sample cube.
  let K : Set (ℝ × ℝ × (Fin n → ℝ)) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
      Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  have hlim : Tendsto
      (fun j ↦ ∫ x, Φ (∫ z, g j z ∂mu) (∫ z, g j z ^ 2 ∂mu)
        (fun k ↦ g j (x k)) ∂Measure.pi (fun _ : Fin n ↦ mu)) atTop
      (𝓝 (∫ x, Φ (∫ z, f z ∂mu) (∫ z, f z ^ 2 ∂mu) (fun k ↦ f (x k))
        ∂Measure.pi (fun _ : Fin n ↦ mu))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun j ↦ ?_) (integrable_const C)
      (fun j ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hcoord : Measurable (fun (x : Fin n → Z) (k : Fin n) ↦ g j (x k)) :=
        measurable_pi_iff.mpr fun k ↦
          (g j).measurable.comp (measurable_pi_apply k)
      exact (hΦ.measurable.comp
        (measurable_const.prodMk (measurable_const.prodMk hcoord))).aestronglyMeasurable
    · exact hC (∫ z, g j z ∂mu, ∫ z, g j z ^ 2 ∂mu, fun k ↦ g j (x k))
        ⟨integral_mem_Icc_of_mem_Icc mu (g j).measurable (hg01 j),
          integral_mem_Icc_of_mem_Icc mu ((g j).measurable.pow_const 2)
            (hgsq01 j),
          fun k _ ↦ hg01 j (x k)⟩
    · have htriple : Tendsto
          (fun j ↦ ((∫ z, g j z ∂mu, ∫ z, g j z ^ 2 ∂mu,
            fun k ↦ g j (x k)) : ℝ × ℝ × (Fin n → ℝ))) atTop
          (𝓝 (∫ z, f z ∂mu, ∫ z, f z ^ 2 ∂mu, fun k ↦ f (x k))) :=
        hmean.prodMk_nhds (hsecond.prodMk_nhds
          (tendsto_pi_nhds.mpr fun k ↦ hg_tendsto (x k)))
      exact (hΦ.tendsto _).comp htriple
  exact le_of_tendsto' hlim hstage

end

end FormalSLT.PACBayes.GeneralObservationTransfer
