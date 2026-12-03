import FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for finite hypothesis classes under a general observation law

Instances of the finite-hypothesis form of the all-sample-size
empirical-Bernstein PAC-Bayes bound, with real-valued observations.

* **Scores of `K` models.**  One observation is the vector of the scores of
  `K` models on one item, each in `[0,1]`, with an arbitrary joint law.  One
  event of mass at most `delta` bounds the mean score of every model at every
  sample size `n ≥ 2`, so the model may be chosen after looking at the scores.
  The choice costs `log K`.
* **Squared error of `K` forecasters.**  One observation is a target in
  `[0,1]` and the forecasts of `K` forecasters, and the loss is the squared
  error.
* **A numerical endpoint.**  For two models, `delta = 1/20` and `n = 4096`,
  if the selected model has observed mean at most `611/10000` and Bessel
  variance at most `278/10000`, its mean score is below `97/1000`.  The
  observed summaries are hypotheses of the statement.  Lean checks the
  arithmetic from the summaries to the endpoint.  The two thresholds are the
  medians that `benchmark/general_observation_empirical_bernstein.py` reports
  for the resampled occupancy predictions at `n = 4096`, rounded up.

* **The premises are met.**  Under a law that always returns one fixed pair
  of scores, the repeating path lies off the event and the first model meets
  both premises of the endpoint.

The observations are iid.  Losses lie in `[0,1]`.
-/

namespace FormalSLT.Examples.CheckGeneralObservationFiniteHypothesis

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationFiniteHypothesis

noncomputable section

/-- The confidence term at sample size `n`: `log(r (r+1)^2 / delta)` with
`r = Nat.log 2 n`. -/
def confidenceTerm (n : ℕ) (delta : ℝ) : ℝ :=
  Real.log
    ((((Nat.log 2 n : ℕ) : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) /
      delta)

/-! ### Scores of `K` models -/

/-- The score of model `k` on an item. -/
def modelScore {K : ℕ} (k : Fin K) (z : Fin K → I) : ℝ := (z k : ℝ)

theorem modelScore_measurable {K : ℕ} (k : Fin K) :
    Measurable (modelScore k) :=
  measurable_subtype_coe.comp (measurable_pi_apply k)

theorem modelScore_mem_Icc {K : ℕ} (k : Fin K) (z : Fin K → I) :
    modelScore k z ∈ Set.Icc (0 : ℝ) 1 :=
  (z k).2

/-- Mean score of a model selected after looking at the scores, at every
sample size, for an arbitrary joint law of the `K` scores. -/
theorem selectedModel_allSampleSizes {K : ℕ} [NeZero K]
    (mu : Measure (Fin K → I)) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → Fin K → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ k : Fin K,
        (∫ z, modelScore k z ∂mu) <
          sampleMean (fun j : Fin n ↦ modelScore k (natSamplePrefix n x j)) +
            (5 / 2 : ℝ) * Real.sqrt
              (sampleVarianceBessel
                  (fun j : Fin n ↦ modelScore k (natSamplePrefix n x j)) *
                (Real.log (K : ℝ) + confidenceTerm n delta) / (n : ℝ)) +
            5 * (Real.log (K : ℝ) + confidenceTerm n delta) / (n : ℝ) := by
  have h := exists_uniformSelectedHypothesisEmpiricalBernstein_event
    mu (fun k : Fin K ↦ modelScore k) modelScore_measurable modelScore_mem_Icc
    hdelta hdelta_one
  simpa [confidenceTerm] using h

/-! ### Squared error of `K` forecasters -/

/-- Squared error of forecaster `k` against the target. -/
def forecastLoss {K : ℕ} (k : Fin K) (z : I × (Fin K → I)) : ℝ :=
  ((z.2 k : ℝ) - (z.1 : ℝ)) ^ 2

theorem forecastLoss_measurable {K : ℕ} (k : Fin K) :
    Measurable (forecastLoss k) := by
  have hq : Measurable (fun z : I × (Fin K → I) ↦ ((z.2 k : I) : ℝ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply k).comp measurable_snd)
  have hy : Measurable (fun z : I × (Fin K → I) ↦ ((z.1 : I) : ℝ)) :=
    measurable_subtype_coe.comp measurable_fst
  exact (hq.sub hy).pow_const 2

theorem forecastLoss_mem_Icc {K : ℕ} (k : Fin K) (z : I × (Fin K → I)) :
    forecastLoss k z ∈ Set.Icc (0 : ℝ) 1 := by
  have hq := (z.2 k).2
  have hy := z.1.2
  unfold forecastLoss
  exact ⟨sq_nonneg _, by nlinarith [hq.1, hq.2, hy.1, hy.2]⟩

/-- Squared-error risk of a forecaster selected after looking at the data, at
every sample size, for an arbitrary joint law of the target and forecasts. -/
theorem selectedForecaster_allSampleSizes {K : ℕ} [NeZero K]
    (mu : Measure (I × (Fin K → I))) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → I × (Fin K → I)),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ k : Fin K,
        (∫ z, forecastLoss k z ∂mu) <
          sampleMean (fun j : Fin n ↦ forecastLoss k (natSamplePrefix n x j)) +
            (5 / 2 : ℝ) * Real.sqrt
              (sampleVarianceBessel
                  (fun j : Fin n ↦ forecastLoss k (natSamplePrefix n x j)) *
                (Real.log (K : ℝ) + confidenceTerm n delta) / (n : ℝ)) +
            5 * (Real.log (K : ℝ) + confidenceTerm n delta) / (n : ℝ) := by
  have h := exists_uniformSelectedHypothesisEmpiricalBernstein_event
    mu (fun k : Fin K ↦ forecastLoss k) forecastLoss_measurable
    forecastLoss_mem_Icc hdelta hdelta_one
  simpa [confidenceTerm] using h

/-! ### A numerical endpoint -/

/-- A rational ceiling for the complexity of two models at `n = 4096` and
`delta = 1/20`. -/
theorem twoModel_complexity_le :
    Real.log (2 : ℝ) + confidenceTerm 4096 (1 / 20 : ℝ) ≤ 1133 / 100 := by
  have hr : Nat.log 2 4096 = 12 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]
    exact Nat.log_pow (by norm_num) 12
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : ((((12 : ℕ) : ℝ) * (((12 : ℕ) : ℝ) + 1) ^ (2 : Nat)) /
      (1 / 20 : ℝ)) = (2 : ℝ) ^ (15 : ℕ) * (40560 / 32768) := by
    norm_num
  have hpow : Real.log ((2 : ℝ) ^ (15 : ℕ)) = 15 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hrest : Real.log (40560 / 32768 : ℝ) ≤ 40560 / 32768 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  unfold confidenceTerm
  rw [hr, hsplit,
    Real.log_mul (x := (2 : ℝ) ^ (15 : ℕ)) (y := 40560 / 32768)
      (by positivity) (by norm_num),
    hpow]
  linarith

theorem twoModel_complexity_nonneg :
    0 ≤ Real.log (2 : ℝ) + confidenceTerm 4096 (1 / 20 : ℝ) := by
  have hr : Nat.log 2 4096 = 12 := by
    rw [show (4096 : ℕ) = 2 ^ 12 by norm_num]
    exact Nat.log_pow (by norm_num) 12
  have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hc : 0 ≤ confidenceTerm 4096 (1 / 20 : ℝ) := by
    unfold confidenceTerm
    rw [hr]
    exact Real.log_nonneg (by norm_num)
  linarith

/-- The arithmetic from observed summaries to the endpoint. -/
theorem twoModel_endpoint_arithmetic {m v L : ℝ}
    (hm : m ≤ 611 / 10000) (hv : v ≤ 278 / 10000)
    (hL0 : 0 ≤ L) (hL : L ≤ 1133 / 100) :
    m + (5 / 2 : ℝ) * Real.sqrt (v * L / 4096) + 5 * L / 4096 <
      97 / 1000 := by
  have harg : v * L / 4096 ≤ (278 / 10000 : ℝ) * (1133 / 100) / 4096 := by
    have hmul : v * L ≤ (278 / 10000 : ℝ) * (1133 / 100) :=
      mul_le_mul hv hL hL0 (by norm_num)
    exact div_le_div_of_nonneg_right hmul (by norm_num)
  have hsqrt : Real.sqrt (v * L / 4096) ≤ 877 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    calc
      v * L / 4096 ≤ (278 / 10000 : ℝ) * (1133 / 100) / 4096 := harg
      _ ≤ (877 / 100000 : ℝ) ^ 2 := by norm_num
  have hlinear : 5 * L / 4096 ≤ 5 * (1133 / 100 : ℝ) / 4096 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hnum : (611 / 10000 : ℝ) + (5 / 2) * (877 / 100000) +
      5 * (1133 / 100) / 4096 < 97 / 1000 := by
    norm_num
  linarith

/-- For two models, `delta = 1/20` and `n = 4096`: off the event, a model with
observed mean at most `611/10000` and Bessel variance at most `278/10000` has
mean score below `97/1000`.  The model may be chosen after looking at the
scores. -/
theorem twoModel_endpoint_at_4096
    (mu : Measure (Fin 2 → I)) [IsProbabilityMeasure mu] :
    ∃ E : Set (ℕ → Fin 2 → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal (1 / 20 : ℝ) ∧
      ∀ x, x ∉ E → ∀ k : Fin 2,
        sampleMean (fun j : Fin 4096 ↦ modelScore k (natSamplePrefix 4096 x j)) ≤
            611 / 10000 →
        sampleVarianceBessel
            (fun j : Fin 4096 ↦ modelScore k (natSamplePrefix 4096 x j)) ≤
            278 / 10000 →
        (∫ z, modelScore k z ∂mu) < 97 / 1000 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    selectedModel_allSampleSizes (K := 2) mu
      (delta := (1 : ℝ) / 20) (by norm_num) (by norm_num)
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx k hmean hvar
  have hbound := hE x hx 4096 (by norm_num) k
  have harith := twoModel_endpoint_arithmetic hmean hvar
    twoModel_complexity_nonneg twoModel_complexity_le
  push_cast at hbound
  exact lt_trans hbound harith

/-! ### The premises of the endpoint are met off the event -/

/-- A pair of scores: the first model scores `1/20`, the second `9/10`. -/
def fixedScores : Fin 2 → I :=
  ![⟨1 / 20, by norm_num, by norm_num⟩, ⟨9 / 10, by norm_num, by norm_num⟩]

/-- The path that repeats `fixedScores`. -/
def fixedPath : ℕ → Fin 2 → I := fun _ ↦ fixedScores

theorem fixedPath_sampleMean :
    sampleMean
        (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) =
      1 / 20 := by
  have h : (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) =
      fun _ : Fin 4096 ↦ (1 / 20 : ℝ) := by
    funext j
    simp [modelScore, natSamplePrefix, fixedPath, fixedScores]
  rw [h]
  exact sampleMean_const (by norm_num) _

theorem fixedPath_sampleVarianceBessel :
    sampleVarianceBessel
        (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) =
      0 := by
  have h : (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) =
      fun _ : Fin 4096 ↦ (1 / 20 : ℝ) := by
    funext j
    simp [modelScore, natSamplePrefix, fixedPath, fixedScores]
  rw [h]
  unfold sampleVarianceBessel
  rw [sampleMean_const (by norm_num)]
  simp

/-- **The endpoint is used on an actual path.**  Under the law that always
returns `fixedScores`, the event carries the endpoint implication of
`twoModel_endpoint_at_4096`, the repeating path lies off it, and the first
model meets both premises there:
its observed mean is `1/20` and its Bessel variance is `0`.  The endpoint
then bounds its mean score, which is `1/20`, below `97/1000`. -/
theorem twoModel_endpoint_premises_met :
    ∃ E : Set (ℕ → Fin 2 → I),
      MeasurableSet E ∧
      Measure.infinitePi
          (fun _ : ℕ ↦ (Measure.dirac fixedScores : Measure (Fin 2 → I))) E ≤
        ENNReal.ofReal (1 / 20 : ℝ) ∧
      (∀ x, x ∉ E → ∀ k : Fin 2,
        sampleMean (fun j : Fin 4096 ↦ modelScore k (natSamplePrefix 4096 x j)) ≤
            611 / 10000 →
        sampleVarianceBessel
            (fun j : Fin 4096 ↦ modelScore k (natSamplePrefix 4096 x j)) ≤
            278 / 10000 →
        (∫ z, modelScore k z
            ∂(Measure.dirac fixedScores : Measure (Fin 2 → I))) < 97 / 1000) ∧
      fixedPath ∉ E ∧
      sampleMean
          (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) ≤
        611 / 10000 ∧
      sampleVarianceBessel
          (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) ≤
        278 / 10000 ∧
      (∫ z, modelScore 0 z ∂(Measure.dirac fixedScores : Measure (Fin 2 → I))) <
        97 / 1000 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    twoModel_endpoint_at_4096 (Measure.dirac fixedScores : Measure (Fin 2 → I))
  have hnot : fixedPath ∉ E := by
    intro hmem
    have hdirac : Measure.infinitePi
        (fun _ : ℕ ↦ (Measure.dirac fixedScores : Measure (Fin 2 → I))) =
        Measure.dirac fixedPath :=
      Measure.infinitePi_dirac (fun _ : ℕ ↦ fixedScores)
    rw [hdirac, Measure.dirac_apply_of_mem hmem] at hEmass
    have hlt : ENNReal.ofReal (1 / 20 : ℝ) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      norm_num
    exact absurd hEmass (not_le.mpr hlt)
  have hmean : sampleMean
      (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) ≤
      611 / 10000 := by
    rw [fixedPath_sampleMean]
    norm_num
  have hvar : sampleVarianceBessel
      (fun j : Fin 4096 ↦ modelScore 0 (natSamplePrefix 4096 fixedPath j)) ≤
      278 / 10000 := by
    rw [fixedPath_sampleVarianceBessel]
    norm_num
  exact ⟨E, hEmeas, hEmass, hE, hnot, hmean, hvar,
    hE fixedPath hnot 0 hmean hvar⟩

end

end FormalSLT.Examples.CheckGeneralObservationFiniteHypothesis

open FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
open FormalSLT.Examples.CheckGeneralObservationFiniteHypothesis

#check @exists_finiteHypothesisEmpiricalBernstein_event
#check @exists_selectedHypothesisEmpiricalBernstein_event
#check @exists_uniformSelectedHypothesisEmpiricalBernstein_event

#print axioms continuousComplexity_toPMF_eq
#print axioms exists_finiteHypothesisEmpiricalBernstein_event
#print axioms posteriorAverage_diracPosterior
#print axioms infiniteEmpiricalBernsteinComplexity_dirac
#print axioms exists_selectedHypothesisEmpiricalBernstein_event
#print axioms exists_uniformSelectedHypothesisEmpiricalBernstein_event
#print axioms modelScore_measurable
#print axioms modelScore_mem_Icc
#print axioms selectedModel_allSampleSizes
#print axioms forecastLoss_measurable
#print axioms forecastLoss_mem_Icc
#print axioms selectedForecaster_allSampleSizes
#print axioms twoModel_complexity_le
#print axioms twoModel_complexity_nonneg
#print axioms twoModel_endpoint_arithmetic
#print axioms twoModel_endpoint_at_4096
#print axioms fixedPath_sampleMean
#print axioms fixedPath_sampleVarianceBessel
#print axioms twoModel_endpoint_premises_met
