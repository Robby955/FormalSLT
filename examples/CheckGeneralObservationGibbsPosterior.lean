import FormalSLT.PACBayes.GeneralObservationGibbsPosterior
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Checks for the Gibbs posterior under a general observation law

The hypothesis is a constant predictor in the unit interval with the uniform
prior, the observation is a real number in the unit interval with an arbitrary
law, and the loss is the squared error.  The Gibbs posterior has a density
against the uniform prior, so it is not a point mass and not a finite mixture.

* **Every law, temperature `sqrt n`.**  One event of mass at most `delta`
  bounds the risk of the Gibbs posterior at every sample size `n ≥ 2`, with
  complexity `sqrt n + log(r (r+1)^2 / delta)`.
* **A numerical receipt.**  Under the law that always returns `1/2`, the
  repeating path lies off the event.  At `n = 4096`, `lam = 64` and
  `delta = 1/20` the Gibbs posterior has risk below `7/20`.

The observations are iid.  Losses lie in `[0,1]`.
-/

namespace FormalSLT.Examples.CheckGeneralObservationGibbsPosterior

open MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.GeneralObservationGibbsPosterior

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

/-! ### Every law, temperature `sqrt n` -/

/-- The Gibbs posterior over constant predictors with temperature `sqrt n`,
for an arbitrary law of the observation, at every sample size. -/
theorem squaredLoss_gibbs_sqrtTemperature
    (mu : Measure I) [IsProbabilityMeasure mu]
    {delta : ℝ} (hdelta : 0 < delta) (hdelta_one : delta < 1) :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal delta ∧
      ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →
        (∫ θ, (∫ z, squaredLoss θ z ∂mu)
            ∂gibbsPosterior (volume : Measure I) squaredLoss n
              (Real.sqrt n) x) <
          (∫ θ, sampleMean
              (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
            ∂gibbsPosterior (volume : Measure I) squaredLoss n
              (Real.sqrt n) x) +
            (5 / 2 : ℝ) * Real.sqrt
              ((∫ θ, sampleVarianceBessel
                  (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
                ∂gibbsPosterior (volume : Measure I) squaredLoss n
                  (Real.sqrt n) x) *
                (Real.sqrt n + Real.log
                  ((((Nat.log 2 n : ℕ) : ℝ) *
                      (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
                (n : ℝ)) +
            5 * (Real.sqrt n + Real.log
              ((((Nat.log 2 n : ℕ) : ℝ) *
                  (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
              (n : ℝ) := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg
      mu (volume : Measure I) squaredLoss_measurable_uncurry
      squaredLoss_mem_Icc hdelta hdelta_one
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx n hn
  exact hE x hx n hn (Real.sqrt n) (Real.sqrt_nonneg _)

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

/-- A rational ceiling for the confidence term at `n = 4096` and
`delta = 1/20`. -/
theorem confidence_le :
    Real.log
        ((((Nat.log 2 4096 : ℕ) : ℝ) *
            (((Nat.log 2 4096 : ℕ) : ℝ) + 1) ^ (2 : Nat)) / (1 / 20 : ℝ)) ≤
      1064 / 100 := by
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
  rw [hr, hsplit,
    Real.log_mul (x := (2 : ℝ) ^ (15 : ℕ)) (y := 40560 / 32768)
      (by positivity) (by norm_num),
    hpow]
  linarith

/-- The right-hand side of the bound is below `7/20` at the values of the
receipt. -/
theorem receipt_bound_lt {Rhat c : ℝ}
    (hRhat : Rhat ≤ 1 / 4) (hc : c ≤ 1064 / 100) :
    Rhat + (5 / 2 : ℝ) * Real.sqrt (0 * (64 + c) / 4096) +
      5 * (64 + c) / 4096 < 7 / 20 := by
  have h0 : Real.sqrt (0 * (64 + c) / 4096) = 0 := by simp
  rw [h0]
  have hlinear : 5 * (64 + c) / 4096 ≤ 5 * (64 + 1064 / 100 : ℝ) / 4096 :=
    div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hnum : (1 / 4 : ℝ) + 5 * (64 + 1064 / 100) / 4096 < 7 / 20 := by
    norm_num
  linarith

/-- The right-hand side of the Gibbs bound for constant predictors under the
squared loss: the posterior average of the empirical risk plus the width. -/
def gibbsUpperBound (n : ℕ) (lam delta : ℝ) (x : ℕ → I) : ℝ :=
  (∫ θ, sampleMean (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
      ∂gibbsPosterior (volume : Measure I) squaredLoss n lam x) +
    (5 / 2 : ℝ) * Real.sqrt
      ((∫ θ, sampleVarianceBessel
          (fun k : Fin n ↦ squaredLoss θ (natSamplePrefix n x k))
        ∂gibbsPosterior (volume : Measure I) squaredLoss n lam x) *
        (lam + Real.log
          ((((Nat.log 2 n : ℕ) : ℝ) *
              (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
        (n : ℝ)) +
    5 * (lam + Real.log
      ((((Nat.log 2 n : ℕ) : ℝ) *
          (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat)) / delta)) /
      (n : ℝ)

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

/-- On the repeating path, at `n = 4096`, `lam = 64` and `delta = 1/20`, the
right-hand side of the Gibbs bound is below `7/20`. -/
theorem gibbsUpperBound_halfPath_lt :
    gibbsUpperBound 4096 64 (1 / 20) halfPath < 7 / 20 := by
  unfold gibbsUpperBound
  simp only [halfPath_sampleMean, halfPath_sampleVarianceBessel,
    integral_zero, Nat.cast_ofNat]
  exact receipt_bound_lt halfPath_gibbs_empiricalRisk_le confidence_le

/-- **A Gibbs posterior with a checked risk bound.**  Under the law that
always returns `1/2`, one event of mass at most `1/20` carries the Gibbs
bound at every sample size and temperature.  The repeating path lies off
that event.  There, at `n = 4096` and `lam = 64`, the right-hand side of the
bound is below `7/20`, so the risk of the Gibbs posterior over constant
predictors is below `7/20`. -/
theorem gibbs_receipt_at_4096 :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi
          (fun _ : ℕ ↦ (Measure.dirac halfObservation : Measure I)) E ≤
        ENNReal.ofReal (1 / 20 : ℝ) ∧
      (∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ lam : ℝ, 0 ≤ lam →
        (∫ θ, (∫ z, squaredLoss θ z
              ∂(Measure.dirac halfObservation : Measure I))
            ∂gibbsPosterior (volume : Measure I) squaredLoss n lam x) <
          gibbsUpperBound n lam (1 / 20) x) ∧
      halfPath ∉ E ∧
      gibbsUpperBound 4096 64 (1 / 20) halfPath < 7 / 20 ∧
      (∫ θ, (∫ z, squaredLoss θ z
            ∂(Measure.dirac halfObservation : Measure I))
          ∂gibbsPosterior (volume : Measure I) squaredLoss 4096 64 halfPath) <
        7 / 20 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg
      (Measure.dirac halfObservation : Measure I) (volume : Measure I)
      squaredLoss_measurable_uncurry squaredLoss_mem_Icc
      (delta := (1 : ℝ) / 20) (by norm_num) (by norm_num)
  have hnot : halfPath ∉ E := by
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
  have hevent : ∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n → ∀ lam : ℝ, 0 ≤ lam →
      (∫ θ, (∫ z, squaredLoss θ z
            ∂(Measure.dirac halfObservation : Measure I))
          ∂gibbsPosterior (volume : Measure I) squaredLoss n lam x) <
        gibbsUpperBound n lam (1 / 20) x :=
    fun x hx n hn lam hlam ↦ hE x hx n hn lam hlam
  exact ⟨E, hEmeas, hEmass, hevent, hnot, gibbsUpperBound_halfPath_lt,
    lt_trans (hevent halfPath hnot 4096 (by norm_num) 64 (by norm_num))
      gibbsUpperBound_halfPath_lt⟩

end

end FormalSLT.Examples.CheckGeneralObservationGibbsPosterior

open FormalSLT.PACBayes.GeneralObservationGibbsPosterior
open FormalSLT.Examples.CheckGeneralObservationGibbsPosterior

#check @exists_gibbsPosteriorEmpiricalBernstein_event
#check @exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg
#check @toReal_klDiv_gibbsPosterior
#check @gibbsPosterior_freeEnergy_le

#print axioms integrable_exp_of_mem_Icc
#print axioms integrable_of_mem_Icc
#print axioms isProbabilityMeasure_tilted_of_mem_Icc
#print axioms llr_tilted_ae_eq
#print axioms integrable_llr_tilted_of_mem_Icc
#print axioms toReal_klDiv_tilted_of_mem_Icc
#print axioms toReal_klDiv_tilted_le
#print axioms tilted_freeEnergy_le
#print axioms sampleMean_mem_Icc
#print axioms measurable_sampleMean_loss
#print axioms measurable_gibbsTilt
#print axioms gibbsTilt_mem_Icc_abs
#print axioms gibbsTilt_mem_Icc_of_nonneg
#print axioms isProbabilityMeasure_gibbsPosterior
#print axioms gibbsPosterior_absolutelyContinuous
#print axioms integrable_llr_gibbsPosterior
#print axioms toReal_klDiv_gibbsPosterior
#print axioms toReal_klDiv_gibbsPosterior_le
#print axioms gibbsPosterior_freeEnergy_le
#print axioms exists_gibbsPosteriorEmpiricalBernstein_event
#print axioms exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms squaredLoss_gibbs_sqrtTemperature
#print axioms halfPath_sampleMean
#print axioms halfPath_sampleVarianceBessel
#print axioms squaredLoss_half_le
#print axioms confidence_le
#print axioms receipt_bound_lt
#print axioms halfPath_gibbs_empiricalRisk_le
#print axioms gibbsUpperBound_halfPath_lt
#print axioms gibbs_receipt_at_4096
