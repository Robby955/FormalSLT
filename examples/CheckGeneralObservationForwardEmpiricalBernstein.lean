import FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein
import FormalSLT.PACBayes.GeneralObservationGibbsPosterior
import FormalSLT.PACBayes.ForwardBesselPACBayesCountable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for the forward bound under a general observation law

The hypothesis is a constant predictor in the unit interval with the uniform
prior, the observation is a real number in the unit interval with an arbitrary
law, and the loss is the squared error.

* **One tilt.**  At tilt `1/2`, one event of mass at most `delta` bounds the
  risk of every admissible posterior at every sample size `n ≥ 2`.  The
  confidence term is `log (1 / delta)` at every sample size.
* **A geometric catalog.**  Tilts `1 / 2^(j+1)` with weights
  `1 / ((j+1) (j+2))` are valid together, so the tilt may be chosen after
  looking at the data.
* **No tilt to choose.**  The tilt is selected from the geometric catalog and
  the width is one square-root expression at every `n ≥ 4`.
* **Numerical receipts.**  Under the law that always returns `1/2`, the
  repeating path lies off the event.  At `n = 4096` and `delta = 1/20`, the
  Gibbs posterior at temperature `64` has risk below `29/100` at tilt `1/2`
  and below `3/10` with the selected tilt.

The observations are iid.  Losses lie in `[0,1]`.
-/

namespace FormalSLT.Examples.CheckGeneralObservationForwardEmpiricalBernstein

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.AnytimeValid
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ForwardBesselPACBayesCountable
open FormalSLT.PACBayes.GeneralObservationGibbsPosterior
open FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein

noncomputable section

/-- Squared error of the constant predictor `θ` on the observation `z`. -/
def squaredLoss (θ : I) (z : I) : ℝ := ((θ : ℝ) - (z : ℝ)) ^ 2

theorem squaredLoss_measurable_uncurry :
    Measurable (Function.uncurry squaredLoss) := by
  have h1 : Measurable fun p : I × I ↦ ((p.1 : I) : ℝ) :=
    measurable_subtype_coe.comp measurable_fst
  have h2 : Measurable fun p : I × I ↦ ((p.2 : I) : ℝ) :=
    measurable_subtype_coe.comp measurable_snd
  exact (h1.sub h2).pow_const 2

theorem squaredLoss_mem_Icc (θ z : I) :
    squaredLoss θ z ∈ Set.Icc (0 : ℝ) 1 := by
  have hθ := θ.2
  have hz := z.2
  unfold squaredLoss
  exact ⟨sq_nonneg _, by nlinarith [hθ.1, hθ.2, hz.1, hz.2]⟩

/-! ### One tilt -/

/-- Constant predictors under the squared loss at tilt `1/2`, for an arbitrary
law of the observation, at every sample size `n ≥ 2`. -/
theorem squaredLoss_forward_halfTilt
    (mu : Measure I) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ posterior : Measure I,
        IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
        Integrable (llr posterior (volume : Measure I)) posterior →
        ∀ n : ℕ, 2 ≤ n →
          (∫ θ, (∫ z, squaredLoss θ z ∂mu) ∂posterior) <
            (∫ θ, sampleMean
                (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
              ∂posterior) +
              ((InformationTheory.klDiv posterior
                    (volume : Measure I)).toReal +
                  Real.log (1 / delta)) / ((n : ℝ) * (1 / 2)) +
              forwardEmpiricalBernsteinPsi (1 / 2) / (1 / 2) *
                ((∫ θ, sampleVarianceBessel
                    (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
                  ∂posterior) +
                  (2 + Real.log n) / (4 * (n : ℝ))) :=
  exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm
    mu (volume : Measure I) squaredLoss_measurable_uncurry
    squaredLoss_mem_Icc (by norm_num) (by norm_num) hdelta

/-! ### A geometric catalog -/

/-- Constant predictors under the squared loss with the geometric catalog of
tilts.  Every atom is valid on the same event. -/
theorem squaredLoss_forward_geometricCatalog
    (mu : Measure I) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ j : ℕ, ∀ posterior : Measure I,
        IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
        Integrable (llr posterior (volume : Measure I)) posterior →
        ∀ n : ℕ, 2 ≤ n →
          (∫ θ, (∫ z, squaredLoss θ z ∂mu) ∂posterior) <
            (∫ θ, sampleMean
                (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
              ∂posterior) +
              ((InformationTheory.klDiv posterior
                    (volume : Measure I)).toReal +
                  Real.log (1 / (delta * polynomialForwardTiltWeight j))) /
                ((n : ℝ) * geometricForwardTilt j) +
              forwardEmpiricalBernsteinPsi (geometricForwardTilt j) /
                  geometricForwardTilt j *
                ((∫ θ, sampleVarianceBessel
                    (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
                  ∂posterior) +
                  (2 + Real.log n) / (4 * (n : ℝ))) :=
  exists_generalForwardEmpiricalBernstein_event_closedForm
    mu (volume : Measure I) squaredLoss_measurable_uncurry
    squaredLoss_mem_Icc polynomialForwardTiltWeight_pos
    polynomialForwardTiltWeight_hasSum geometricForwardTilt_pos
    geometricForwardTilt_lt_one hdelta

/-! ### A numerical receipt -/

/-- The observation `1/2`. -/
def halfObservation : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The path that repeats `1/2`. -/
def halfPath : ℕ → I := fun _ ↦ halfObservation

theorem halfPath_sampleMean (θ : I) :
    sampleMean
        (fun k : Fin 4096 ↦ squaredLoss θ (natSamplePrefix 4096 halfPath k)) =
      squaredLoss θ halfObservation := by
  have h : (fun k : Fin 4096 ↦
      squaredLoss θ (natSamplePrefix 4096 halfPath k)) =
      fun _ : Fin 4096 ↦ squaredLoss θ halfObservation := by
    funext k
    simp [natSamplePrefix, halfPath]
  rw [h]
  exact sampleMean_const (by norm_num) _

theorem halfPath_sampleVarianceBessel (θ : I) :
    sampleVarianceBessel
        (fun k : Fin 4096 ↦ squaredLoss θ (natSamplePrefix 4096 halfPath k)) =
      0 := by
  have h : (fun k : Fin 4096 ↦
      squaredLoss θ (natSamplePrefix 4096 halfPath k)) =
      fun _ : Fin 4096 ↦ squaredLoss θ halfObservation := by
    funext k
    simp [natSamplePrefix, halfPath]
  rw [h]
  unfold sampleVarianceBessel
  rw [sampleMean_const (by norm_num)]
  simp

theorem squaredLoss_half_le (θ : I) :
    squaredLoss θ halfObservation ≤ 1 / 4 := by
  have hθ := θ.2
  unfold squaredLoss halfObservation
  simp only
  nlinarith [hθ.1, hθ.2]

/-- A rational ceiling for the tilt function at `1/2`. -/
theorem psi_half_le : forwardEmpiricalBernsteinPsi (1 / 2) ≤ 1932 / 10000 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  unfold forwardEmpiricalBernsteinPsi
  rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.log_inv]
  linarith

theorem log_4096_nonneg : 0 ≤ Real.log (4096 : ℝ) :=
  Real.log_nonneg (by norm_num)

/-- A rational ceiling for `log 4096`. -/
theorem log_4096_le : Real.log (4096 : ℝ) ≤ 832 / 100 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [h]
  linarith

/-- A rational ceiling for the confidence term at `delta = 1/20`. -/
theorem log_20_le : Real.log (1 / (1 / 20 : ℝ)) ≤ 303 / 100 := by
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : (1 / (1 / 20 : ℝ)) = (2 : ℝ) ^ (4 : ℕ) * (5 / 4) := by
    norm_num
  have hpow : Real.log ((2 : ℝ) ^ (4 : ℕ)) = 4 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hrest : Real.log (5 / 4 : ℝ) ≤ 5 / 4 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [hsplit,
    Real.log_mul (x := (2 : ℝ) ^ (4 : ℕ)) (y := 5 / 4)
      (by positivity) (by norm_num),
    hpow]
  linarith

/-- The right-hand side of the fixed-tilt bound is below `29/100` at the
values of the receipt. -/
theorem receipt_bound_lt {Rhat K L20 psi L : ℝ}
    (hRhat : Rhat ≤ 1 / 4) (hK : K ≤ 64) (hL20 : L20 ≤ 303 / 100)
    (hpsi : psi ≤ 1932 / 10000) (hL0 : 0 ≤ L) (hL : L ≤ 832 / 100) :
    Rhat + (K + L20) / (4096 * (1 / 2)) +
      psi / (1 / 2) * (0 + (2 + L) / (4 * 4096)) < 29 / 100 := by
  have h1 : (K + L20) / (4096 * (1 / 2)) ≤
      (64 + 303 / 100 : ℝ) / (4096 * (1 / 2)) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hfrac : (2 + L) / (4 * 4096) ≤ (2 + 832 / 100 : ℝ) / (4 * 4096) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hfrac0 : 0 ≤ (2 + L) / (4 * 4096) :=
    div_nonneg (by linarith) (by norm_num)
  have h2 : psi / (1 / 2) * (0 + (2 + L) / (4 * 4096)) ≤
      (1932 / 10000 : ℝ) / (1 / 2) *
        (0 + (2 + 832 / 100) / (4 * 4096)) :=
    mul_le_mul (div_le_div_of_nonneg_right hpsi (by norm_num))
      (by linarith) (by linarith) (by norm_num)
  have hnum : (1 / 4 : ℝ) + (64 + 303 / 100) / (4096 * (1 / 2)) +
      (1932 / 10000) / (1 / 2) * (0 + (2 + 832 / 100) / (4 * 4096)) <
      29 / 100 := by
    norm_num
  linarith

/-- The right-hand side of the forward bound at tilt `1/2` for constant
predictors under the squared loss. -/
def halfTiltUpperBound (n : ℕ) (delta : ℝ) (posterior : Measure I)
    (x : ℕ → I) : ℝ :=
  (∫ θ, sampleMean (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
      ∂posterior) +
    ((InformationTheory.klDiv posterior (volume : Measure I)).toReal +
        Real.log (1 / delta)) / ((n : ℝ) * (1 / 2)) +
    forwardEmpiricalBernsteinPsi (1 / 2) / (1 / 2) *
      ((∫ θ, sampleVarianceBessel
          (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
        ∂posterior) +
        (2 + Real.log n) / (4 * (n : ℝ)))

/-- The Gibbs posterior at temperature `64` on the repeating path has
empirical risk at most `1/4`. -/
theorem halfPath_gibbs_empiricalRisk_le :
    (∫ θ, squaredLoss θ halfObservation
      ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) ≤
      1 / 4 := by
  haveI : IsProbabilityMeasure
      (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) :=
    isProbabilityMeasure_gibbsPosterior (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096 64 halfPath
  have hmeas : Measurable fun θ : I ↦ squaredLoss θ halfObservation :=
    squaredLoss_measurable_uncurry.comp
      (measurable_id.prodMk measurable_const)
  calc (∫ θ, squaredLoss θ halfObservation
        ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
      ≤ ∫ _θ, (1 / 4 : ℝ)
        ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath :=
        integral_mono
          (integrable_of_mem_Icc _ hmeas fun θ ↦ squaredLoss_mem_Icc θ _)
          (integrable_const _) squaredLoss_half_le
    _ = 1 / 4 := by simp

/-- Under the law that always returns `1/2`, an event of mass at most `1/20`
does not contain the repeating path. -/
theorem halfPath_notMem {E : Set (ℕ → I)}
    (hEmass : Measure.infinitePi
        (fun _ : ℕ ↦ (Measure.dirac halfObservation : Measure I)) E ≤
      ENNReal.ofReal (1 / 20 : ℝ)) :
    halfPath ∉ E := by
  intro hmem
  have hdirac : Measure.infinitePi
      (fun _ : ℕ ↦ (Measure.dirac halfObservation : Measure I)) =
      Measure.dirac halfPath :=
    Measure.infinitePi_dirac (fun _ : ℕ ↦ halfObservation)
  rw [hdirac, Measure.dirac_apply_of_mem hmem] at hEmass
  have hlt : ENNReal.ofReal (1 / 20 : ℝ) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    norm_num
  exact absurd hEmass (not_le.mpr hlt)

/-- On the repeating path, at `n = 4096` and `delta = 1/20`, the right-hand
side of the forward bound at tilt `1/2` for the Gibbs posterior at
temperature `64` is below `29/100`. -/
theorem halfTiltUpperBound_halfPath_lt :
    halfTiltUpperBound 4096 (1 / 20)
        (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
        halfPath < 29 / 100 := by
  have hK := toReal_klDiv_gibbsPosterior_le (volume : Measure I)
    squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096
    (lam := 64) (by norm_num) halfPath
  unfold halfTiltUpperBound
  simp only [halfPath_sampleMean, halfPath_sampleVarianceBessel,
    integral_zero, Nat.cast_ofNat]
  exact receipt_bound_lt halfPath_gibbs_empiricalRisk_le hK log_20_le
    psi_half_le log_4096_nonneg log_4096_le

/-- **A checked risk bound from the forward theorem.**  Under the law that
always returns `1/2`, one event of mass at most `1/20` carries the forward
bound at tilt `1/2` for every admissible posterior and every `n ≥ 2`.  The
repeating path lies off that event.  There, at `n = 4096`, the right-hand
side of the bound for the Gibbs posterior at temperature `64` is below
`29/100`, so the risk of that posterior is below `29/100`. -/
theorem forward_receipt_at_4096 :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi
          (fun _ : ℕ ↦ (Measure.dirac halfObservation : Measure I)) E ≤
        ENNReal.ofReal (1 / 20 : ℝ) ∧
      (∀ x, x ∉ E → ∀ posterior : Measure I,
        IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
        Integrable (llr posterior (volume : Measure I)) posterior →
        ∀ n : ℕ, 2 ≤ n →
          (∫ θ, (∫ z, squaredLoss θ z
                ∂(Measure.dirac halfObservation : Measure I)) ∂posterior) <
            halfTiltUpperBound n (1 / 20) posterior x) ∧
      halfPath ∉ E ∧
      halfTiltUpperBound 4096 (1 / 20)
          (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
          halfPath < 29 / 100 ∧
      (∫ θ, (∫ z, squaredLoss θ z
            ∂(Measure.dirac halfObservation : Measure I))
          ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) <
        29 / 100 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    squaredLoss_forward_halfTilt
      (Measure.dirac halfObservation : Measure I)
      (delta := (1 : ℝ) / 20) (by norm_num)
  have hnot : halfPath ∉ E := halfPath_notMem hEmass
  haveI : IsProbabilityMeasure
      (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) :=
    isProbabilityMeasure_gibbsPosterior (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096 64 halfPath
  have hevent : ∀ x, x ∉ E → ∀ posterior : Measure I,
      IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
      Integrable (llr posterior (volume : Measure I)) posterior →
      ∀ n : ℕ, 2 ≤ n →
        (∫ θ, (∫ z, squaredLoss θ z
              ∂(Measure.dirac halfObservation : Measure I)) ∂posterior) <
          halfTiltUpperBound n (1 / 20) posterior x :=
    fun x hx posterior hprob hac hint n hn ↦
      hE x hx posterior hprob hac hint n hn
  have hbound := hevent halfPath hnot
    (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
    inferInstance
    (gibbsPosterior_absolutelyContinuous (volume : Measure I)
      squaredLoss 4096 64 halfPath)
    (integrable_llr_gibbsPosterior (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096 64 halfPath)
    4096 (by norm_num)
  exact ⟨E, hEmeas, hEmass, hevent, hnot, halfTiltUpperBound_halfPath_lt,
    lt_trans hbound halfTiltUpperBound_halfPath_lt⟩

/-! ### No tilt to choose -/

/-- Constant predictors under the squared loss with the selected tilt, for an
arbitrary law of the observation, at every sample size `n ≥ 4`. -/
theorem squaredLoss_forward_selectedTilt
    (mu : Measure I) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta ≤ 1) :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ posterior : Measure I,
        IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
        Integrable (llr posterior (volume : Measure I)) posterior →
        ∀ n : ℕ, 4 ≤ n →
          (∫ θ, (∫ z, squaredLoss θ z ∂mu) ∂posterior) <
            (∫ θ, sampleMean
                (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
              ∂posterior) +
              (5 / 2 : ℝ) * Real.sqrt
                (2 * forwardSelectedTiltComplexity n delta
                    (volume : Measure I) posterior *
                  ((∫ θ, sampleVarianceBessel
                      (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
                    ∂posterior) +
                    (2 + Real.log n) / (4 * (n : ℝ))) / (n : ℝ)) +
              2 * forwardSelectedTiltComplexity n delta
                  (volume : Measure I) posterior / (n : ℝ) :=
  exists_generalForwardSelectedTiltEmpiricalBernstein_event
    mu (volume : Measure I) squaredLoss_measurable_uncurry
    squaredLoss_mem_Icc hdelta hdelta_one

/-- A rational ceiling for the confidence term of the selected tilt at
`n = 4096` and `delta = 1/20`. -/
theorem selected_confidence_le :
    Real.log
        ((((Nat.log 4 4096 : ℕ) : ℝ) + 2) *
          (((Nat.log 4 4096 : ℕ) : ℝ) + 3) / (1 / 20 : ℝ)) ≤ 734 / 100 := by
  have hr : Nat.log 4 4096 = 6 := by
    rw [show (4096 : ℕ) = 4 ^ 6 by norm_num]
    exact Nat.log_pow (by norm_num) 6
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hsplit : ((((6 : ℕ) : ℝ) + 2) * (((6 : ℕ) : ℝ) + 3) /
      (1 / 20 : ℝ)) = (2 : ℝ) ^ (10 : ℕ) * (1440 / 1024) := by
    norm_num
  have hpow : Real.log ((2 : ℝ) ^ (10 : ℕ)) = 10 * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hrest : Real.log (1440 / 1024 : ℝ) ≤ 1440 / 1024 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [hr, hsplit,
    Real.log_mul (x := (2 : ℝ) ^ (10 : ℕ)) (y := 1440 / 1024)
      (by positivity) (by norm_num),
    hpow]
  linarith

/-- The right-hand side of the selected-tilt bound is below `3/10` at the
values of the receipt. -/
theorem selected_receipt_bound_lt {Rhat A L : ℝ}
    (hRhat : Rhat ≤ 1 / 4) (hA : A ≤ 7134 / 100)
    (hL0 : 0 ≤ L) (hL : L ≤ 832 / 100) :
    Rhat + (5 / 2 : ℝ) * Real.sqrt
        (2 * A * (0 + (2 + L) / (4 * 4096)) / 4096) + 2 * A / 4096 <
      3 / 10 := by
  have hfrac0 : 0 ≤ (2 + L) / (4 * 4096) :=
    div_nonneg (by linarith) (by norm_num)
  have hfrac : (2 + L) / (4 * 4096) ≤ (2 + 832 / 100 : ℝ) / (4 * 4096) :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hprod : A * (0 + (2 + L) / (4 * 4096)) ≤
      (7134 / 100 : ℝ) * (0 + (2 + 832 / 100) / (4 * 4096)) :=
    mul_le_mul hA (by linarith) (by linarith) (by norm_num)
  have hsqrt : Real.sqrt (2 * A * (0 + (2 + L) / (4 * 4096)) / 4096) ≤
      47 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have hnum : 2 * ((7134 / 100 : ℝ) * (0 + (2 + 832 / 100) / (4 * 4096))) /
        4096 ≤ (47 / 10000) ^ 2 := by
      norm_num
    have hle : 2 * A * (0 + (2 + L) / (4 * 4096)) / 4096 ≤
        2 * ((7134 / 100 : ℝ) * (0 + (2 + 832 / 100) / (4 * 4096))) / 4096 := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 2))
        (by norm_num : (0 : ℝ) ≤ 4096)
      linarith
    linarith
  have h2A : 2 * A / 4096 ≤ 2 * (7134 / 100 : ℝ) / 4096 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hnum : (1 / 4 : ℝ) + 5 / 2 * (47 / 10000) +
      2 * (7134 / 100) / 4096 < 3 / 10 := by
    norm_num
  linarith

/-- The right-hand side of the selected-tilt forward bound for constant
predictors under the squared loss. -/
def selectedTiltUpperBound (n : ℕ) (delta : ℝ) (posterior : Measure I)
    (x : ℕ → I) : ℝ :=
  (∫ θ, sampleMean (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
      ∂posterior) +
    (5 / 2 : ℝ) * Real.sqrt
      (2 * forwardSelectedTiltComplexity n delta
          (volume : Measure I) posterior *
        ((∫ θ, sampleVarianceBessel
            (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
          ∂posterior) +
          (2 + Real.log n) / (4 * (n : ℝ))) / (n : ℝ)) +
    2 * forwardSelectedTiltComplexity n delta
        (volume : Measure I) posterior / (n : ℝ)

/-- On the repeating path, at `n = 4096` and `delta = 1/20`, the right-hand
side of the selected-tilt bound for the Gibbs posterior at temperature `64`
is below `3/10`. -/
theorem selectedTiltUpperBound_halfPath_lt :
    selectedTiltUpperBound 4096 (1 / 20)
        (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
        halfPath < 3 / 10 := by
  have hK := toReal_klDiv_gibbsPosterior_le (volume : Measure I)
    squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096
    (lam := 64) (by norm_num) halfPath
  have hA : forwardSelectedTiltComplexity 4096 (1 / 20)
      (volume : Measure I)
      (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) ≤
      7134 / 100 := by
    unfold forwardSelectedTiltComplexity
    linarith [selected_confidence_le]
  unfold selectedTiltUpperBound
  simp only [halfPath_sampleMean, halfPath_sampleVarianceBessel,
    integral_zero, Nat.cast_ofNat]
  exact selected_receipt_bound_lt halfPath_gibbs_empiricalRisk_le hA
    log_4096_nonneg log_4096_le

/-- **A checked risk bound with the selected tilt.**  Under the law that
always returns `1/2`, one event of mass at most `1/20` carries the
selected-tilt bound for every admissible posterior and every `n ≥ 4`.  The
repeating path lies off that event.  There, at `n = 4096`, the right-hand
side of the bound for the Gibbs posterior at temperature `64` is below
`3/10`, so the risk of that posterior is below `3/10`. -/
theorem selected_receipt_at_4096 :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi
          (fun _ : ℕ ↦ (Measure.dirac halfObservation : Measure I)) E ≤
        ENNReal.ofReal (1 / 20 : ℝ) ∧
      (∀ x, x ∉ E → ∀ posterior : Measure I,
        IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
        Integrable (llr posterior (volume : Measure I)) posterior →
        ∀ n : ℕ, 4 ≤ n →
          (∫ θ, (∫ z, squaredLoss θ z
                ∂(Measure.dirac halfObservation : Measure I)) ∂posterior) <
            selectedTiltUpperBound n (1 / 20) posterior x) ∧
      halfPath ∉ E ∧
      selectedTiltUpperBound 4096 (1 / 20)
          (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
          halfPath < 3 / 10 ∧
      (∫ θ, (∫ z, squaredLoss θ z
            ∂(Measure.dirac halfObservation : Measure I))
          ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) <
        3 / 10 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    squaredLoss_forward_selectedTilt
      (Measure.dirac halfObservation : Measure I)
      (delta := (1 : ℝ) / 20) (by norm_num) (by norm_num)
  have hnot : halfPath ∉ E := halfPath_notMem hEmass
  haveI : IsProbabilityMeasure
      (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) :=
    isProbabilityMeasure_gibbsPosterior (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096 64 halfPath
  have hevent : ∀ x, x ∉ E → ∀ posterior : Measure I,
      IsProbabilityMeasure posterior → posterior ≪ (volume : Measure I) →
      Integrable (llr posterior (volume : Measure I)) posterior →
      ∀ n : ℕ, 4 ≤ n →
        (∫ θ, (∫ z, squaredLoss θ z
              ∂(Measure.dirac halfObservation : Measure I)) ∂posterior) <
          selectedTiltUpperBound n (1 / 20) posterior x :=
    fun x hx posterior hprob hac hint n hn ↦
      hE x hx posterior hprob hac hint n hn
  have hbound := hevent halfPath hnot
    (gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath)
    inferInstance
    (gibbsPosterior_absolutelyContinuous (volume : Measure I)
      squaredLoss 4096 64 halfPath)
    (integrable_llr_gibbsPosterior (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc 4096 64 halfPath)
    4096 (by norm_num)
  exact ⟨E, hEmeas, hEmass, hevent, hnot, selectedTiltUpperBound_halfPath_lt,
    lt_trans hbound selectedTiltUpperBound_halfPath_lt⟩

end

end FormalSLT.Examples.CheckGeneralObservationForwardEmpiricalBernstein

open FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein
open FormalSLT.Examples.CheckGeneralObservationForwardEmpiricalBernstein

#check @exists_generalForwardFixedTiltEmpiricalBernstein_event
#check @exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm
#check @exists_generalForwardEmpiricalBernstein_event
#check @exists_generalForwardEmpiricalBernstein_event_closedForm
#check @exists_generalForwardSelectedTiltEmpiricalBernstein_event

#print axioms comap_coord_le_prefixFiltration
#print axioms measurable_coord_prefixFiltration
#print axioms indep_coord_prefixFiltration
#print axioms condExp_coord_prefixFiltration
#print axioms populationRisk_mem_Icc
#print axioms observedLoss_incrementAdapted
#print axioms stronglyMeasurable_forwardLowerProcess_of_coordinates
#print axioms stronglyMeasurable_iidForwardLowerProcess
#print axioms forwardPrefixMean_const
#print axioms forwardHybridBesselPenalty_le_bessel
#print axioms integral_forwardHybridBesselPenalty_le_bessel
#print axioms forwardWidth_le_closedForm
#print axioms exists_measurable_exceptionalEvent
#print axioms exists_generalForwardFixedTiltEmpiricalBernstein_event
#print axioms exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm
#print axioms exists_generalForwardEmpiricalBernstein_event
#print axioms exists_generalForwardEmpiricalBernstein_event_closedForm
#print axioms forwardSelectedEnvelope_le_sqrt
#print axioms exists_generalForwardSelectedTiltEmpiricalBernstein_event
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms squaredLoss_forward_halfTilt
#print axioms squaredLoss_forward_geometricCatalog
#print axioms halfPath_sampleMean
#print axioms halfPath_sampleVarianceBessel
#print axioms squaredLoss_half_le
#print axioms psi_half_le
#print axioms log_4096_nonneg
#print axioms log_4096_le
#print axioms log_20_le
#print axioms receipt_bound_lt
#print axioms halfPath_gibbs_empiricalRisk_le
#print axioms halfPath_notMem
#print axioms halfTiltUpperBound_halfPath_lt
#print axioms forward_receipt_at_4096
#print axioms squaredLoss_forward_selectedTilt
#print axioms selected_confidence_le
#print axioms selected_receipt_bound_lt
#print axioms selectedTiltUpperBound_halfPath_lt
#print axioms selected_receipt_at_4096
