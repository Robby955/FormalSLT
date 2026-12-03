/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationReversePACBayes
import FormalSLT.PACBayes.FiniteEmpiricalBernsteinReverseSqrt

/-!
# The square-root reverse-epoch bound under a general observation law

`GeneralObservationReversePACBayes` proves a reverse-epoch PAC-Bayes bound
with one fixed tilt.  This module combines finitely many tilts and removes the
tilt from the statement, for iid observations from an arbitrary probability
measure and a jointly measurable `[0,1]`-valued loss.

* A finite catalog of nonnegative tilts with full-support weights has one
  crossing event of mass at most `delta > 0`.  Off it, any atom with a
  positive tilt that meets the balance condition gives a risk bound.
* With the dyadic catalog of `FiniteEmpiricalBernsteinSqrt`, some atom is
  within a constant factor of the best tilt, which gives the bound

  `R < Rhat + (5/4) sqrt(2 Vhat L / m) + (5/2) L / m`,

  where `L` is the Kullback-Leibler term plus the logarithm of the catalog
  size over `delta`, and `m` is the lower endpoint of the epoch.

The crossing events are measurable, which a later stitch over epochs uses.
The result covers one epoch with a finite horizon.  The dyadic scales, the
weights and the grid depth are the existing definitions, and the optimization
over the grid is the existing lemma `exists_dyadicScale_optimizer_bound`.
-/

namespace FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open FormalSLT.PACBayesKL
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.FiniteEmpiricalBernsteinSqrt
open FormalSLT.PACBayes.FiniteEmpiricalBernsteinReverseSqrt
open FormalSLT.PACBayes.GeneralObservationVarianceReverse
open FormalSLT.PACBayes.GeneralObservationReversePACBayes

noncomputable section

/-! ### From the dyadic atoms to the square-root form -/

/-- If a quantity `R` satisfies the fixed-tilt bound at every atom of the
dyadic catalog and the last atom reaches the variance optimizer, then `R`
satisfies the square-root bound.  All quantities are real numbers; the
observation law does not enter. -/
theorem lt_sqrt_form_of_dyadic_atoms
    (J : ℕ) {m : ℕ} (hm : 2 ≤ m) {R E V KL delta : ℝ}
    (hKL : 0 ≤ KL) (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (hV : 0 ≤ V)
    (hcover :
      finiteEmpiricalBernsteinDyadicScale J ^ (2 : Nat) * V ≤
        2 * ((KL + Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ)))
    (hatom : ∀ j : Fin (J + 1),
      R < E +
          (KL + Real.log
            (1 / (delta * finiteEmpiricalBernsteinDyadicWeight J j))) /
            (finiteEmpiricalBernsteinTiltOfScale
              (finiteEmpiricalBernsteinDyadicScale j.1) * (m : ℝ)) +
          (finiteEmpiricalBernsteinEtaOfScale
              (finiteEmpiricalBernsteinDyadicScale j.1) /
            finiteEmpiricalBernsteinTiltOfScale
              (finiteEmpiricalBernsteinDyadicScale j.1)) * V) :
    R < E +
        (5 / 4 : ℝ) * Real.sqrt
          (2 * V * (KL + Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ)) +
        (5 / 2 : ℝ) * (KL + Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ) := by
  let L := KL + Real.log (((J : ℝ) + 1) / delta)
  let A := L / (m : ℝ)
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hm)
  have hratio : 1 < ((J : ℝ) + 1) / delta := by
    rw [lt_div_iff₀ hdelta]
    have hJ0 : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
    linarith
  have hL_pos : 0 < L := by
    dsimp [L]
    have hlog := Real.log_pos hratio
    linarith
  have hA_pos : 0 < A := div_pos hL_pos hmR
  have hcover' : finiteEmpiricalBernsteinDyadicScale J ^ (2 : Nat) * V ≤
      2 * A := hcover
  obtain ⟨j, hj⟩ := exists_dyadicScale_optimizer_bound J hA_pos hV hcover'
  have hlogweight :
      Real.log (1 / (delta * finiteEmpiricalBernsteinDyadicWeight J j)) =
        Real.log (((J : ℝ) + 1) / delta) := by
    congr 1
    unfold finiteEmpiricalBernsteinDyadicWeight
    field_simp [hdelta.ne']
  have hbase := hatom j
  rw [hlogweight] at hbase
  have hcomplexity :
      L / (finiteEmpiricalBernsteinTiltOfScale
          (finiteEmpiricalBernsteinDyadicScale j.1) * (m : ℝ)) =
        L / (finiteEmpiricalBernsteinDyadicScale j.1 * (m : ℝ)) +
          2 * L / (m : ℝ) := by
    unfold finiteEmpiricalBernsteinTiltOfScale
    field_simp [hmR.ne',
      (finiteEmpiricalBernsteinDyadicScale_pos j.1).ne']
  have hvariance :
      (finiteEmpiricalBernsteinEtaOfScale
          (finiteEmpiricalBernsteinDyadicScale j.1) /
        finiteEmpiricalBernsteinTiltOfScale
          (finiteEmpiricalBernsteinDyadicScale j.1)) * V =
        (finiteEmpiricalBernsteinDyadicScale j.1 / 2) * V := by
    rw [finiteEmpiricalBernsteinEta_div_tilt
      (finiteEmpiricalBernsteinDyadicScale_pos j.1)]
  change R < E +
      L / (finiteEmpiricalBernsteinTiltOfScale
        (finiteEmpiricalBernsteinDyadicScale j.1) * (m : ℝ)) +
      (finiteEmpiricalBernsteinEtaOfScale
        (finiteEmpiricalBernsteinDyadicScale j.1) /
        finiteEmpiricalBernsteinTiltOfScale
          (finiteEmpiricalBernsteinDyadicScale j.1)) * V at hbase
  rw [hcomplexity, hvariance] at hbase
  have hterm1 :
      L / (finiteEmpiricalBernsteinDyadicScale j.1 * (m : ℝ)) =
        A / finiteEmpiricalBernsteinDyadicScale j.1 := by
    dsimp [A]
    field_simp [hmR.ne',
      (finiteEmpiricalBernsteinDyadicScale_pos j.1).ne']
  have hterm2 : 2 * L / (m : ℝ) = 2 * A := by
    dsimp [A]
    ring
  rw [hterm1, hterm2] at hbase
  change R < E + (5 / 4 : ℝ) * Real.sqrt (2 * V * L / (m : ℝ)) +
    (5 / 2 : ℝ) * L / (m : ℝ)
  have hsimplify :
      A / finiteEmpiricalBernsteinDyadicScale j.1 + 2 * A +
          (finiteEmpiricalBernsteinDyadicScale j.1 / 2) * V ≤
        (5 / 4 : ℝ) * Real.sqrt (2 * V * L / (m : ℝ)) +
          (5 / 2 : ℝ) * L / (m : ℝ) := by
    have hsqrt : Real.sqrt (2 * A * V) =
        Real.sqrt (2 * V * L / (m : ℝ)) := by
      congr 1
      dsimp [A]
      ring
    calc
      A / finiteEmpiricalBernsteinDyadicScale j.1 + 2 * A +
            (finiteEmpiricalBernsteinDyadicScale j.1 / 2) * V ≤
          (5 / 4 : ℝ) * Real.sqrt (2 * A * V) + A / 2 + 2 * A := by
        nlinarith [hj]
      _ = (5 / 4 : ℝ) * Real.sqrt (2 * V * L / (m : ℝ)) +
            (5 / 2 : ℝ) * L / (m : ℝ) := by
        rw [hsqrt]
        dsimp [A]
        ring
  linarith

variable {κ Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

/-! ### Measurability of the crossing event -/

/-- The prior mixture is a measurable function of the sample at every reverse
time. -/
theorem measurable_reverseJointMeanVariancePriorMixture
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : ℝ) (k : ℕ) :
    Measurable
      (reverseJointMeanVariancePriorMixture prior N hN m mu ell t eta k) :=
  ((reverseJointMeanVariancePriorMixture_stronglyAdapted
    prior mu N hN m hell_meas hell t eta k).mono
      ((reverseBesselFiltration (Z := Z) N).le k)).measurable

/-- The crossing event of one fixed-tilt epoch is measurable. -/
theorem measurableSet_reverseJointMeanVarianceBadPaths
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta delta : ℝ) :
    MeasurableSet
      (reverseJointMeanVarianceBadPaths prior N hN m mu ell t eta delta) := by
  have hsup : Measurable (fun x : Fin N → Z ↦
      (Finset.range (N - m + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ reverseJointMeanVariancePriorMixture
          prior N hN m mu ell t eta k x)) :=
    Finset.measurable_range_sup'' fun k _ ↦
      measurable_reverseJointMeanVariancePriorMixture
        prior mu N hN m hell_meas hell t eta k
  exact measurableSet_le measurable_const hsup

/-! ### Finite tilt catalogs -/

/-- The union of the fixed-tilt crossing events over a weighted catalog of
tilts, with confidence `delta * w c` at the atom `c`. -/
def reverseJointMeanVarianceCatalogBadPaths
    (w : κ → ℝ) (prior : Measure Θ) (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) (ell : Θ → Z → ℝ) (t eta : κ → ℝ) (delta : ℝ) :
    Set (Fin N → Z) :=
  ⋃ c : κ, reverseJointMeanVarianceBadPaths
    prior N hN m mu ell (t c) (eta c) (delta * w c)

/-- The catalog crossing event is measurable. -/
theorem measurableSet_reverseJointMeanVarianceCatalogBadPaths [Countable κ]
    (w : κ → ℝ) (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : κ → ℝ)
    (delta : ℝ) :
    MeasurableSet
      (reverseJointMeanVarianceCatalogBadPaths
        w prior N hN m mu ell t eta delta) :=
  MeasurableSet.iUnion fun c ↦
    measurableSet_reverseJointMeanVarianceBadPaths
      prior mu N hN m hell_meas hell (t c) (eta c) (delta * w c)

/-- The catalog crossing event has mass at most `delta`. -/
theorem reverseJointMeanVarianceCatalogBadPaths_mass_le_delta [Fintype κ]
    (w : κ → ℝ) (hw : IsFullSupportPMF w)
    (prior : Measure Θ) [IsProbabilityMeasure prior]
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (t eta : κ → ℝ)
    (ht : ∀ c, 0 ≤ t c) (heta : ∀ c, 0 ≤ eta c)
    (hkappa : ∀ c, 0 ≤ finiteJointMeanVarianceKappa m (eta c))
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        (reverseJointMeanVarianceCatalogBadPaths
          w prior N hN m mu ell t eta delta) ≤ ENNReal.ofReal delta := by
  let muN : Measure (Fin N → Z) := Measure.pi (fun _ : Fin N ↦ mu)
  have hentry (c : κ) :
      muN (reverseJointMeanVarianceBadPaths
        prior N hN m mu ell (t c) (eta c) (delta * w c)) ≤
        ENNReal.ofReal (delta * w c) :=
    reverseJointMeanVarianceBadPaths_mass_le_delta
      prior mu N m hN hm hell_meas hell (ht c) (heta c) (hkappa c)
      (mul_pos hdelta (hw.pos c))
  change muN (⋃ c : κ, reverseJointMeanVarianceBadPaths
    prior N hN m mu ell (t c) (eta c) (delta * w c)) ≤ ENNReal.ofReal delta
  calc
    muN (⋃ c : κ, reverseJointMeanVarianceBadPaths
          prior N hN m mu ell (t c) (eta c) (delta * w c)) ≤
        ∑' c : κ, muN (reverseJointMeanVarianceBadPaths
          prior N hN m mu ell (t c) (eta c) (delta * w c)) :=
      measure_iUnion_le _
    _ ≤ ∑' c : κ, ENNReal.ofReal (delta * w c) :=
      ENNReal.tsum_le_tsum hentry
    _ = ∑ c : κ, ENNReal.ofReal (delta * w c) := by rw [tsum_fintype]
    _ = ENNReal.ofReal (∑ c : κ, delta * w c) := by
      symm
      exact ENNReal.ofReal_sum_of_nonneg
        (fun c _ ↦ mul_nonneg hdelta.le (hw.nonneg c))
    _ = ENNReal.ofReal delta := by
      congr 1
      rw [← Finset.mul_sum, hw.sum_one, mul_one]

/-- Off the catalog crossing event, any atom `c` of the catalog with a
positive tilt `t c` that meets the balance condition gives the fixed-tilt risk
bound at confidence `delta * w c`, for every posterior that is absolutely
continuous with respect to the prior and has an integrable log-likelihood
ratio. -/
theorem reverseJointMeanVarianceCatalog_posteriorRisk_prefix_lt_of_not_mem
    [Fintype κ] (w : κ → ℝ) (hw : IsFullSupportPMF w)
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    (t eta : κ → ℝ) {delta : ℝ} (hdelta : 0 < delta) (x : Fin N → Z)
    (hx : x ∉ reverseJointMeanVarianceCatalogBadPaths
      w prior N hN m mu ell t eta delta)
    (c : κ) (htc : 0 < t c)
    (hbalance :
      (m : ℝ) * (Real.exp (t c) - 1 - t c) ≤
        Real.exp (-t c) * finiteJointMeanVarianceKappa m (eta c))
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (ell θ) x ∂posterior) +
        ((InformationTheory.klDiv posterior prior).toReal +
          Real.log (1 / (delta * w c))) / (t c * (m : ℝ)) +
        (eta c / t c) *
          (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) := by
  have hfixed : x ∉ reverseJointMeanVarianceBadPaths
      prior N hN m mu ell (t c) (eta c) (delta * w c) := by
    intro hbad
    exact hx (Set.mem_iUnion.mpr ⟨c, hbad⟩)
  exact reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem
    prior posterior hposteriorPrior mu N m s hN hm hms hsN hell_meas hell
    htc hbalance (mul_pos hdelta (hw.pos c)) x hfixed hllr

/-! ### The dyadic catalog -/

/-- The crossing event of the `J + 1` dyadic tilts. -/
def empiricalBernsteinReverseDyadicFailure
    (J N : ℕ) (hN : 2 ≤ N) (m : ℕ) (mu : Measure Z) (prior : Measure Θ)
    (ell : Θ → Z → ℝ) (delta : ℝ) : Set (Fin N → Z) :=
  reverseJointMeanVarianceCatalogBadPaths
    (finiteEmpiricalBernsteinDyadicWeight J) prior N hN m mu ell
    (fun j : Fin (J + 1) ↦ finiteEmpiricalBernsteinTiltOfScale
      (finiteEmpiricalBernsteinDyadicScale j.1))
    (fun j : Fin (J + 1) ↦ finiteEmpiricalBernsteinEtaOfScale
      (finiteEmpiricalBernsteinDyadicScale j.1)) delta

/-- The dyadic crossing event is measurable. -/
theorem measurableSet_empiricalBernsteinReverseDyadicFailure
    (J N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (delta : ℝ) :
    MeasurableSet
      (empiricalBernsteinReverseDyadicFailure J N hN m mu prior ell delta) :=
  measurableSet_reverseJointMeanVarianceCatalogBadPaths
    (finiteEmpiricalBernsteinDyadicWeight J) prior mu N hN m hell_meas hell
    _ _ delta

/-- The dyadic crossing event has mass at most `delta`. -/
theorem empiricalBernsteinReverseDyadicFailure_mass_le_delta
    (J N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        (empiricalBernsteinReverseDyadicFailure
          J N hN m mu prior ell delta) ≤ ENNReal.ofReal delta := by
  apply reverseJointMeanVarianceCatalogBadPaths_mass_le_delta
    (finiteEmpiricalBernsteinDyadicWeight J)
    (finiteEmpiricalBernsteinDyadicWeight_isFullSupportPMF J)
    prior mu N m hN hm hell_meas hell
  · intro j
    exact finiteEmpiricalBernsteinTiltOfScale_nonneg
      (finiteEmpiricalBernsteinDyadicScale_pos j.1).le
  · intro j
    exact finiteEmpiricalBernsteinEtaOfScale_nonneg
      (finiteEmpiricalBernsteinDyadicScale_pos j.1).le
  · intro j
    exact finiteJointMeanVarianceKappa_scale_nonneg hm.1
      (finiteEmpiricalBernsteinDyadicScale_pos j.1)
      (finiteEmpiricalBernsteinDyadicScale_le_two j.1)
  · exact hdelta

/-- The posterior integral of the prefix Bessel variances lies in `[0,1/2]`.
This is the posterior mean of the variances of the individual hypotheses, not
the variance of a posterior-averaged loss. -/
theorem integral_prefixBesselVariance_mem_Icc
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    {N u : ℕ} (hu_two : 2 ≤ u) (hu : u ≤ N) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (x : Fin N → Z) :
    (∫ θ, prefixBesselVariance hu (ell θ) x ∂posterior) ∈
      Set.Icc (0 : ℝ) (1 / 2 : ℝ) := by
  have hint := integrable_prefixBesselVariance_parameter
    posterior hu_two hu hell_meas hell x
  have hmem (θ : Θ) :=
    prefixBesselVariance_mem_Icc_of_bounded hu_two hu (hell θ) x
  constructor
  · exact integral_nonneg fun θ ↦ (hmem θ).1
  · calc
      (∫ θ, prefixBesselVariance hu (ell θ) x ∂posterior) ≤
          ∫ _θ, (1 : ℝ) / 2 ∂posterior :=
        integral_mono hint (integrable_const ((1 : ℝ) / 2))
          fun θ ↦ (hmem θ).2
      _ = (1 : ℝ) / 2 := by simp

/-- Square-root bound for a dyadic catalog whose last atom reaches the
variance optimizer.  One event serves every posterior that is absolutely
continuous with respect to the prior and has an integrable log-likelihood
ratio. -/
theorem empiricalBernsteinReverseDyadic_posteriorRisk_prefix_lt_sqrt_of_not_mem
    (J N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : Fin N → Z)
    (hx : x ∉ empiricalBernsteinReverseDyadicFailure
      J N hN m mu prior ell delta)
    (hllr : Integrable (llr posterior prior) posterior)
    (hcover :
      finiteEmpiricalBernsteinDyadicScale J ^ (2 : Nat) *
          (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) ≤
        2 * (((InformationTheory.klDiv posterior prior).toReal +
          Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ))) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (ell θ) x ∂posterior) +
        (5 / 4 : ℝ) * Real.sqrt
          (2 * (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) *
            ((InformationTheory.klDiv posterior prior).toReal +
              Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ((InformationTheory.klDiv posterior prior).toReal +
            Real.log (((J : ℝ) + 1) / delta)) / (m : ℝ) := by
  refine lt_sqrt_form_of_dyadic_atoms J hm ENNReal.toReal_nonneg hdelta
    hdelta_one
    (integral_prefixBesselVariance_mem_Icc
      posterior (hm.trans hms) hsN hell_meas hell x).1
    hcover (fun j ↦ ?_)
  exact reverseJointMeanVarianceCatalog_posteriorRisk_prefix_lt_of_not_mem
    (finiteEmpiricalBernsteinDyadicWeight J)
    (finiteEmpiricalBernsteinDyadicWeight_isFullSupportPMF J)
    prior posterior hposteriorPrior mu N m s hN hm hms hsN hell_meas hell
    (fun j : Fin (J + 1) ↦ finiteEmpiricalBernsteinTiltOfScale
      (finiteEmpiricalBernsteinDyadicScale j.1))
    (fun j : Fin (J + 1) ↦ finiteEmpiricalBernsteinEtaOfScale
      (finiteEmpiricalBernsteinDyadicScale j.1))
    hdelta x hx j
    (finiteEmpiricalBernsteinTiltOfScale_pos
      (finiteEmpiricalBernsteinDyadicScale_pos j.1))
    (finiteJointMeanVariance_balance_of_scale hm
      (finiteEmpiricalBernsteinDyadicScale_pos j.1)
      (finiteEmpiricalBernsteinDyadicScale_le_two j.1))
    hllr

/-! ### The canonical grid -/

/-- The dyadic crossing event with the canonical grid depth of the endpoint
`m`. -/
def empiricalBernsteinReverseSqrtFailure
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ) (mu : Measure Z) (prior : Measure Θ)
    (ell : Θ → Z → ℝ) (delta : ℝ) : Set (Fin N → Z) :=
  empiricalBernsteinReverseDyadicFailure
    (finiteEmpiricalBernsteinGridDepth m) N hN m mu prior ell delta

/-- The canonical crossing event is measurable. -/
theorem measurableSet_empiricalBernsteinReverseSqrtFailure
    (N : ℕ) (hN : 2 ≤ N) (m : ℕ)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (delta : ℝ) :
    MeasurableSet
      (empiricalBernsteinReverseSqrtFailure N hN m mu prior ell delta) :=
  measurableSet_empiricalBernsteinReverseDyadicFailure
    (finiteEmpiricalBernsteinGridDepth m) N hN m mu prior hell_meas hell delta

/-- The canonical crossing event has mass at most `delta`. -/
theorem empiricalBernsteinReverseSqrtFailure_mass_le_delta
    (N m : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m ∧ m ≤ N)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.pi (fun _ : Fin N ↦ mu)
        (empiricalBernsteinReverseSqrtFailure N hN m mu prior ell delta) ≤
      ENNReal.ofReal delta :=
  empiricalBernsteinReverseDyadicFailure_mass_le_delta
    (finiteEmpiricalBernsteinGridDepth m) N m hN hm mu prior hell_meas hell
    hdelta

/-- The smallest scale of the canonical grid is at most the variance optimizer. -/
theorem empiricalBernsteinReverseGridDepth_coverage
    {N m s : ℕ} (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    (prior posterior : Measure Θ) [IsProbabilityMeasure posterior]
    {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : Fin N → Z) :
    finiteEmpiricalBernsteinDyadicScale
          (finiteEmpiricalBernsteinGridDepth m) ^ (2 : Nat) *
        (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) ≤
      2 * (((InformationTheory.klDiv posterior prior).toReal +
          Real.log
            ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) /
              delta)) / (m : ℝ)) := by
  have hJpos : 0 < finiteEmpiricalBernsteinGridDepth m :=
    finiteEmpiricalBernsteinGridDepth_pos hm
  have hJoneR :
      (1 : ℝ) ≤ ((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) := by
    exact_mod_cast hJpos
  have hratio : (2 : ℝ) ≤
      (((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) / delta := by
    rw [le_div_iff₀ hdelta]
    nlinarith
  have hloghalf : (1 : ℝ) / 2 ≤
      Real.log
        ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) / delta) := by
    calc
      (1 : ℝ) / 2 = 1 - (2 : ℝ)⁻¹ := by norm_num
      _ ≤ Real.log 2 := Real.one_sub_inv_le_log_of_pos (by norm_num)
      _ ≤ Real.log
          ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) / delta) :=
        Real.log_le_log (by norm_num) hratio
  have hKL : 0 ≤ (InformationTheory.klDiv posterior prior).toReal :=
    ENNReal.toReal_nonneg
  have hVmem := integral_prefixBesselVariance_mem_Icc
    posterior (hm.trans hms) hsN hell_meas hell x
  exact finiteEmpiricalBernsteinGridDepth_coverage_of_half_le_complexity
    hm hVmem.1 hVmem.2 (by linarith)

/-- **Square-root reverse-epoch empirical-Bernstein PAC-Bayes, general law.**

For iid observations from an arbitrary probability measure and a jointly
measurable `[0,1]`-valued loss, one event of mass at most `delta` serves every
prefix size `s` with `m ≤ s ≤ N` and every posterior that is absolutely
continuous with respect to the prior and has an integrable log-likelihood
ratio.  The denominator is the lower endpoint `m` of the epoch. -/
theorem empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem
    (N m s : ℕ) (hN : 2 ≤ N) (hm : 2 ≤ m) (hms : m ≤ s) (hsN : s ≤ N)
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : Fin N → Z)
    (hx : x ∉ empiricalBernsteinReverseSqrtFailure N hN m mu prior ell delta)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, prefixSampleMean hsN (ell θ) x ∂posterior) +
        (5 / 4 : ℝ) * Real.sqrt
          (2 * (∫ θ, prefixBesselVariance hsN (ell θ) x ∂posterior) *
            ((InformationTheory.klDiv posterior prior).toReal +
              Real.log
                ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) /
                  delta)) / (m : ℝ)) +
        (5 / 2 : ℝ) *
          ((InformationTheory.klDiv posterior prior).toReal +
            Real.log
              ((((finiteEmpiricalBernsteinGridDepth m : ℕ) : ℝ) + 1) /
                delta)) / (m : ℝ) :=
  empiricalBernsteinReverseDyadic_posteriorRisk_prefix_lt_sqrt_of_not_mem
    (finiteEmpiricalBernsteinGridDepth m) N m s hN hm hms hsN mu
    prior posterior hposteriorPrior hell_meas hell hdelta hdelta_one x hx hllr
    (empiricalBernsteinReverseGridDepth_coverage
      hm hms hsN prior posterior hell_meas hell hdelta hdelta_one x)

end

end FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt
