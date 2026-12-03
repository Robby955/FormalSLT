/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt
import FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch

/-!
# All-sample-size empirical-Bernstein PAC-Bayes for a general observation law

`ContinuousInfiniteEmpiricalBernsteinStitch` proves an empirical-Bernstein
PAC-Bayes bound that holds for every sample size on one infinite iid path, for
a finite observation type.  This module proves the same bound when the
observations come from an arbitrary probability measure `mu` on an arbitrary
measurable space.

The hypotheses on the loss `ell : Θ → Z → ℝ` are joint measurability,
`Measurable (Function.uncurry ell)`, and values in `[0,1]`.

There is one measurable set `E` of infinite paths, depending on the prior and
not on the posterior, with `Measure.infinitePi (fun _ ↦ mu) E ≤ delta`.  Off
`E`, every sample size `n ≥ 2` and every posterior that is absolutely
continuous with respect to the prior and has an integrable log-likelihood
ratio satisfy

`R < Rhat_n + (5/2) sqrt(Vhat_n * L_n / n) + 5 L_n / n`.

Here `R` is the posterior-averaged population risk, `Rhat_n` the
posterior-averaged mean of the first `n` losses, `Vhat_n` the posterior
average of the Bessel variances of the individual hypotheses, and `L_n` is
`continuousInfiniteEmpiricalBernsteinComplexity`, the Kullback-Leibler term
plus `log (r (r + 1)^2 / delta)` with `r = Nat.log 2 n`.

The proof stitches the reverse epochs of
`GeneralObservationEmpiricalBernsteinReverseSqrt` over dyadic blocks of sample
sizes.  The epochs, their confidence levels and the complexity term are the
existing definitions.  It is an offline stitch, not a forward e-process or an
optional-stopping theorem, and the loss is bounded.
-/

namespace FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch

open Finset BigOperators MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
open FormalSLT.PACBayes.FiniteJointMeanVarianceReverse
open FormalSLT.PACBayes.FiniteEmpiricalBernsteinSqrt
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.InfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt

noncomputable section

/-! ### From the dyadic floor to the sample size -/

/-- If `m ≤ n ≤ 2 m`, the square-root bound with denominator `m` and constants
`5/4`, `5/2` implies the bound with denominator `n` and constants `5/2`, `5`.
All quantities are real numbers. -/
theorem lt_sampleSize_form_of_floor_form
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hn2m : n ≤ 2 * m)
    {R E V L : ℝ} (hV : 0 ≤ V) (hL : 0 < L)
    (hbase : R < E + (5 / 4 : ℝ) * Real.sqrt (2 * V * L / (m : ℝ)) +
      (5 / 2 : ℝ) * L / (m : ℝ)) :
    R < E + (5 / 2 : ℝ) * Real.sqrt (V * L / (n : ℝ)) + 5 * L / (n : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (by omega : 0 < m)
  have hnR : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  have hn2mR : (n : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast hn2m
  have hrecip : 1 / (m : ℝ) ≤ 2 / (n : ℝ) := by
    rw [div_le_div_iff₀ hmR hnR]
    simpa using hn2mR
  have hsarg : 2 * V * L / (m : ℝ) ≤ 4 * (V * L / (n : ℝ)) := by
    calc
      2 * V * L / (m : ℝ) = (2 * V * L) * (1 / (m : ℝ)) := by ring
      _ ≤ (2 * V * L) * (2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrecip (by positivity)
      _ = 4 * (V * L / (n : ℝ)) := by ring
  have hsqrt := Real.sqrt_le_sqrt hsarg
  have hsqrt_four : Real.sqrt (4 * (V * L / (n : ℝ))) =
      2 * Real.sqrt (V * L / (n : ℝ)) := by
    calc
      Real.sqrt (4 * (V * L / (n : ℝ))) =
          Real.sqrt 4 * Real.sqrt (V * L / (n : ℝ)) :=
        Real.sqrt_mul (by norm_num) (V * L / (n : ℝ))
      _ = 2 * Real.sqrt (V * L / (n : ℝ)) := by
        have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
          convert Real.sqrt_sq_eq_abs (2 : ℝ) using 1 <;> norm_num
        rw [hsqrt4]
  rw [hsqrt_four] at hsqrt
  have hsqrt_term :
      (5 / 4 : ℝ) * Real.sqrt (2 * V * L / (m : ℝ)) ≤
        (5 / 2 : ℝ) * Real.sqrt (V * L / (n : ℝ)) := by
    nlinarith
  have hLdiv : L / (m : ℝ) ≤ 2 * L / (n : ℝ) := by
    calc
      L / (m : ℝ) = L * (1 / (m : ℝ)) := by ring
      _ ≤ L * (2 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrecip hL.le
      _ = 2 * L / (n : ℝ) := by ring
  have hlinear_term :
      (5 / 2 : ℝ) * L / (m : ℝ) ≤ 5 * L / (n : ℝ) := by
    calc
      (5 / 2 : ℝ) * L / (m : ℝ) = (5 / 2 : ℝ) * (L / (m : ℝ)) := by
        ring
      _ ≤ (5 / 2 : ℝ) * (2 * L / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLdiv (by norm_num)
      _ = 5 * L / (n : ℝ) := by ring
  linarith

variable {Θ Z : Type*} [MeasurableSpace Θ] [MeasurableSpace Z]

/-! ### Prefix statistics of an infinite path -/

omit [MeasurableSpace Z] in
/-- The prefix mean of a restricted infinite path is the mean of its first
`s` losses. -/
theorem prefixSampleMean_natSamplePrefix {s N : ℕ} (hsN : s ≤ N)
    (ell : Z → ℝ) (x : ℕ → Z) :
    prefixSampleMean hsN ell (natSamplePrefix N x) =
      sampleMean (fun k : Fin s ↦ ell (natSamplePrefix s x k)) :=
  rfl

omit [MeasurableSpace Z] in
/-- The prefix Bessel variance of a restricted infinite path is the Bessel
variance of its first `s` losses. -/
theorem prefixBesselVariance_natSamplePrefix {s N : ℕ} (hsN : s ≤ N)
    (ell : Z → ℝ) (x : ℕ → Z) :
    prefixBesselVariance hsN ell (natSamplePrefix N x) =
      sampleVarianceBessel (fun k : Fin s ↦ ell (natSamplePrefix s x k)) :=
  rfl

/-! ### One event on the infinite iid product space -/

/-- The crossing event of the dyadic epoch `q`, at confidence
`reverseDyadicEpochConfidence delta q`. -/
def generalReverseDyadicEpochFailure
    (q : ℕ) (mu : Measure Z) (prior : Measure Θ) (ell : Θ → Z → ℝ)
    (delta : ℝ) : Set (Fin (reverseDyadicEpochHorizon q) → Z) :=
  empiricalBernsteinReverseSqrtFailure
    (reverseDyadicEpochHorizon q) (reverseDyadicEpochHorizon_two_le q)
    (reverseDyadicEpochFloor q) mu prior ell
    (reverseDyadicEpochConfidence delta q)

/-- The exceptional set of infinite paths: the union over the dyadic epochs of
the epoch crossing events, each read off a finite prefix of the path.  It
depends on the prior and not on any posterior. -/
def generalInfiniteEmpiricalBernsteinFailure
    (mu : Measure Z) (prior : Measure Θ) (ell : Θ → Z → ℝ)
    (delta : ℝ) : Set (ℕ → Z) :=
  ⋃ q : ℕ, natSamplePrefix (reverseDyadicEpochHorizon q) ⁻¹'
    generalReverseDyadicEpochFailure q mu prior ell delta

/-- The exceptional set is measurable. -/
theorem measurableSet_generalInfiniteEmpiricalBernsteinFailure
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (delta : ℝ) :
    MeasurableSet
      (generalInfiniteEmpiricalBernsteinFailure mu prior ell delta) :=
  MeasurableSet.iUnion fun q ↦
    (measurableSet_empiricalBernsteinReverseSqrtFailure
      (reverseDyadicEpochHorizon q) (reverseDyadicEpochHorizon_two_le q)
      (reverseDyadicEpochFloor q) mu prior hell_meas hell
      (reverseDyadicEpochConfidence delta q)).preimage
      (measurable_natSamplePrefix (reverseDyadicEpochHorizon q))

/-- The exceptional set has mass at most `delta` under the infinite iid
product law. -/
theorem generalInfiniteEmpiricalBernsteinFailure_mass_le_delta
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) :
    Measure.infinitePi (fun _ : ℕ ↦ mu)
        (generalInfiniteEmpiricalBernsteinFailure mu prior ell delta) ≤
      ENNReal.ofReal delta := by
  unfold generalInfiniteEmpiricalBernsteinFailure
  apply natPrefix_iUnion_mass_le mu
    reverseDyadicEpochHorizon (reverseDyadicEpochConfidence delta)
    (fun q ↦ generalReverseDyadicEpochFailure q mu prior ell delta)
  · intro q
    exact (reverseDyadicEpochConfidence_pos hdelta q).le
  · exact reverseDyadicEpochConfidence_summable delta
  · intro q
    exact empiricalBernsteinReverseSqrtFailure_mass_le_delta
      (reverseDyadicEpochHorizon q) (reverseDyadicEpochFloor q)
      (reverseDyadicEpochHorizon_two_le q)
      ⟨reverseDyadicEpochFloor_two_le q,
        reverseDyadicEpochFloor_le_horizon q⟩
      mu prior hell_meas hell
      (reverseDyadicEpochConfidence_pos hdelta q)
  · rw [reverseDyadicEpochConfidence_tsum]

/-- When `0 < delta < 1` some infinite path lies off the exceptional set, so
the risk bound is not vacuous. -/
theorem generalInfiniteEmpiricalBernsteinFailure_compl_nonempty
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    (generalInfiniteEmpiricalBernsteinFailure mu prior ell delta)ᶜ.Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
  have hmass := generalInfiniteEmpiricalBernsteinFailure_mass_le_delta
    mu prior hell_meas hell hdelta
  rw [hempty, measure_univ] at hmass
  exact absurd hmass (not_le.mpr (ENNReal.ofReal_lt_one.mpr hdelta_one))

/-! ### The risk bound off the exceptional set -/

/-- Off the exceptional set, every `n ≥ 2` and every admissible posterior obey
the bound whose denominator is the dyadic floor of `n`. -/
theorem generalInfiniteEmpiricalBernstein_posteriorRisk_lt_of_not_mem
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : ℕ → Z)
    (hx : x ∉ generalInfiniteEmpiricalBernsteinFailure mu prior ell delta)
    (n : ℕ) (hn : 2 ≤ n)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
        ∂posterior) +
        (5 / 4 : ℝ) * Real.sqrt
          (2 * (∫ θ, sampleVarianceBessel
              (fun k : Fin n ↦ ell θ (natSamplePrefix n x k)) ∂posterior) *
            continuousInfiniteEmpiricalBernsteinComplexity
              n delta prior posterior /
            (reverseDyadicEpochFloor (reverseDyadicEpochIndex n) : ℝ)) +
        (5 / 2 : ℝ) *
          continuousInfiniteEmpiricalBernsteinComplexity
            n delta prior posterior /
          (reverseDyadicEpochFloor (reverseDyadicEpochIndex n) : ℝ) := by
  have hspec := reverseDyadicEpochIndex_spec hn
  have hmn : reverseDyadicEpochFloor (reverseDyadicEpochIndex n) ≤ n :=
    hspec.1
  have hnN : n ≤ reverseDyadicEpochHorizon (reverseDyadicEpochIndex n) :=
    Nat.le_of_lt hspec.2
  have hconf_pos :=
    reverseDyadicEpochConfidence_pos hdelta (reverseDyadicEpochIndex n)
  have hconf_one :=
    reverseDyadicEpochConfidence_lt_one hdelta_one (reverseDyadicEpochIndex n)
  have hxq :
      natSamplePrefix
          (reverseDyadicEpochHorizon (reverseDyadicEpochIndex n)) x ∉
        empiricalBernsteinReverseSqrtFailure
          (reverseDyadicEpochHorizon (reverseDyadicEpochIndex n))
          (reverseDyadicEpochHorizon_two_le (reverseDyadicEpochIndex n))
          (reverseDyadicEpochFloor (reverseDyadicEpochIndex n)) mu prior ell
          (reverseDyadicEpochConfidence delta (reverseDyadicEpochIndex n)) := by
    intro hxq
    exact hx (Set.mem_iUnion.mpr ⟨reverseDyadicEpochIndex n, hxq⟩)
  have hfinite :=
    empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem
      (reverseDyadicEpochHorizon (reverseDyadicEpochIndex n))
      (reverseDyadicEpochFloor (reverseDyadicEpochIndex n)) n
      (reverseDyadicEpochHorizon_two_le (reverseDyadicEpochIndex n))
      (reverseDyadicEpochFloor_two_le (reverseDyadicEpochIndex n)) hmn hnN
      mu prior posterior hposteriorPrior hell_meas hell hconf_pos hconf_one
      (natSamplePrefix
        (reverseDyadicEpochHorizon (reverseDyadicEpochIndex n)) x)
      hxq hllr
  rw [reverseDyadicEpoch_ratio (reverseDyadicEpochIndex n) hdelta.ne']
    at hfinite
  have hq1 : reverseDyadicEpochIndex n + 1 = Nat.log 2 n :=
    reverseDyadicEpochIndex_add_one hn
  have hq2 : reverseDyadicEpochIndex n + 2 = Nat.log 2 n + 1 := by omega
  have hq1R : ((reverseDyadicEpochIndex n : ℕ) : ℝ) + 1 =
      (Nat.log 2 n : ℝ) := by
    exact_mod_cast hq1
  have hq2R : ((reverseDyadicEpochIndex n : ℕ) : ℝ) + 2 =
      (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast hq2
  have hcomplexity :
      (InformationTheory.klDiv posterior prior).toReal +
          Real.log
            (((((reverseDyadicEpochIndex n : ℕ) : ℝ) + 1) *
              (((reverseDyadicEpochIndex n : ℕ) : ℝ) + 2) ^ (2 : Nat)) /
                delta) =
        continuousInfiniteEmpiricalBernsteinComplexity
          n delta prior posterior := by
    unfold continuousInfiniteEmpiricalBernsteinComplexity
    rw [hq1R, hq2R]
  rw [hcomplexity] at hfinite
  simp only [prefixSampleMean_natSamplePrefix,
    prefixBesselVariance_natSamplePrefix] at hfinite
  exact hfinite

/-- The posterior integral of the Bessel variances of the first `n` losses is
nonnegative. -/
theorem integral_sampleVarianceBessel_natSamplePrefix_nonneg
    (posterior : Measure Θ) [IsProbabilityMeasure posterior]
    {n : ℕ} (hn : 2 ≤ n) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1) (x : ℕ → Z) :
    0 ≤ ∫ θ, sampleVarianceBessel
      (fun k : Fin n ↦ ell θ (natSamplePrefix n x k)) ∂posterior :=
  (integral_prefixBesselVariance_mem_Icc
    posterior hn le_rfl hell_meas hell (natSamplePrefix n x)).1

/-- Off the exceptional set, every `n ≥ 2` and every admissible posterior obey
the bound with denominator `n` and constants `5/2` and `5`. -/
theorem generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior posterior : Measure Θ)
    [IsProbabilityMeasure prior] [IsProbabilityMeasure posterior]
    (hposteriorPrior : posterior ≪ prior) {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1)
    (x : ℕ → Z)
    (hx : x ∉ generalInfiniteEmpiricalBernsteinFailure mu prior ell delta)
    (n : ℕ) (hn : 2 ≤ n)
    (hllr : Integrable (llr posterior prior) posterior) :
    (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
      (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
        ∂posterior) +
        (5 / 2 : ℝ) * Real.sqrt
          ((∫ θ, sampleVarianceBessel
              (fun k : Fin n ↦ ell θ (natSamplePrefix n x k)) ∂posterior) *
            continuousInfiniteEmpiricalBernsteinComplexity
              n delta prior posterior / (n : ℝ)) +
        5 * continuousInfiniteEmpiricalBernsteinComplexity
          n delta prior posterior / (n : ℝ) := by
  have hn2m : n ≤ 2 * reverseDyadicEpochFloor (reverseDyadicEpochIndex n) := by
    have hspec := (reverseDyadicEpochIndex_spec hn).2
    rw [reverseDyadicEpochHorizon_eq_two_mul_floor] at hspec
    exact Nat.le_of_lt hspec
  exact lt_sampleSize_form_of_floor_form
    (reverseDyadicEpochFloor_two_le (reverseDyadicEpochIndex n)) hn hn2m
    (integral_sampleVarianceBessel_natSamplePrefix_nonneg
      posterior hn hell_meas hell x)
    (continuousInfiniteEmpiricalBernsteinComplexity_pos
      hn hdelta hdelta_one prior posterior)
    (generalInfiniteEmpiricalBernstein_posteriorRisk_lt_of_not_mem
      mu prior posterior hposteriorPrior hell_meas hell hdelta hdelta_one
      x hx n hn hllr)

/-- **All-sample-size empirical-Bernstein PAC-Bayes for a general observation
law.**

Let `mu` be a probability measure on a measurable space `Z`, `prior` a
probability measure on a measurable space `Θ`, and `ell : Θ → Z → ℝ` a jointly
measurable loss with values in `[0,1]`.  For `0 < delta < 1` there is one
measurable set of infinite iid paths, depending on the prior and not on the
posterior, with mass at most `delta`.  Off it, every `n ≥ 2` and every
posterior probability measure that is absolutely continuous with respect to
the prior and has an integrable log-likelihood ratio satisfy

`R < Rhat_n + (5/2) sqrt(Vhat_n * L_n / n) + 5 L_n / n`.

The variance is the posterior integral of the Bessel variance of each
hypothesis's first `n` losses. -/
theorem exists_generalInfiniteEmpiricalBernstein_event
    (mu : Measure Z) [IsProbabilityMeasure mu]
    (prior : Measure Θ) [IsProbabilityMeasure prior] {ell : Θ → Z → ℝ}
    (hell_meas : Measurable (Function.uncurry ell))
    (hell : ∀ θ z, ell θ z ∈ Set.Icc (0 : ℝ) 1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Z),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        ∀ posterior : Measure Θ, IsProbabilityMeasure posterior →
          posterior ≪ prior →
          Integrable (llr posterior prior) posterior →
          (∫ θ, (∫ z, ell θ z ∂mu) ∂posterior) <
            (∫ θ, sampleMean (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                ((∫ θ, sampleVarianceBessel
                    (fun k : Fin n ↦ ell θ (natSamplePrefix n x k))
                  ∂posterior) *
                  continuousInfiniteEmpiricalBernsteinComplexity
                    n delta prior posterior / (n : ℝ)) +
              5 * continuousInfiniteEmpiricalBernsteinComplexity
                n delta prior posterior / (n : ℝ) := by
  refine ⟨generalInfiniteEmpiricalBernsteinFailure mu prior ell delta,
    measurableSet_generalInfiniteEmpiricalBernsteinFailure
      mu prior hell_meas hell delta,
    generalInfiniteEmpiricalBernsteinFailure_mass_le_delta
      mu prior hell_meas hell hdelta, ?_⟩
  intro x hx n hn posterior hposteriorProb hposteriorPrior hllr
  letI : IsProbabilityMeasure posterior := hposteriorProb
  exact generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem
    mu prior posterior hposteriorPrior hell_meas hell hdelta hdelta_one
    x hx n hn hllr

end

end FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
