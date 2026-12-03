import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.FinitePMFBridge
import FormalSLT.PACBayes.GaussianMeasureKL
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Numerical receipt for real-valued observations

A concrete instance of `exists_generalInfiniteEmpiricalBernstein_event` whose
right-hand side is strictly below one.

Observations lie in the unit interval and follow an arbitrary probability
measure, for example the uniform law.  The hypothesis space is `ℝ × Bool`.
Its continuous coordinate has a standard Gaussian prior and a shifted Gaussian
posterior; its Boolean coordinate stays fair under both.  A hypothesis
predicts the value `0` or `1`, flipping the Boolean coordinate according to
the sign of the Gaussian coordinate, and the loss is the squared error
`(prediction - z)^2`.  The loss is real-valued, depends on both coordinates,
and attains both endpoints of `[0,1]` for every hypothesis.

The posterior has no point masses and has exact Kullback-Leibler divergence
`1/32` from the prior.  On every path its empirical risk is at most `1/2`,
because the two Boolean values predict `0` and `1` and
`z^2 + (1 - z)^2 ≤ 1`.  At `n = 2^20` and `delta = 1/2` the
empirical-Bernstein correction is strictly below `1/2`, so the bound produced
by the theorem is strictly below one.

The posterior is fixed.  The receipt does not exercise a posterior chosen
from the data.
-/

namespace FormalSLT.Examples.CheckGeneralObservationInfiniteEmpiricalBernsteinWitness

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped unitInterval
open FormalSLT.PACBayes
open FormalSLT.PACBayesKL
open FormalSLT.Statistics
open FormalSLT.Statistics.ClassicalEstimation
open FormalSLT.PACBayes.InfiniteProductMeasureBridge
open FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
open FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt
open FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
open scoped ENNReal

noncomputable section

/-! ### Prior and posterior -/

abbrev GaussianCoordinate := GaussianParameterSpace 1
abbrev Hypothesis := GaussianCoordinate × Bool

def priorGaussianParams : SphericalGaussianParams 1 where
  mean := fun _ ↦ 0
  variance := 1
  variance_pos := by norm_num

def posteriorGaussianParams : SphericalGaussianParams 1 where
  mean := fun _ ↦ (1 : ℝ) / 4
  variance := 1
  variance_pos := by norm_num

def priorGaussian : Measure GaussianCoordinate :=
  sphericalGaussianMeasure priorGaussianParams

def posteriorGaussian : Measure GaussianCoordinate :=
  sphericalGaussianMeasure posteriorGaussianParams

/-- Uniform probability mass on the Boolean coordinate. -/
def boolPMF : Bool → ℝ := fun _ ↦ (1 : ℝ) / 2

theorem boolPMF_isPMF : IsPMF boolPMF := by
  constructor
  · intro b
    norm_num [boolPMF]
  · simp [boolPMF]

def boolMeasure : Measure Bool := boolPMF_isPMF.toPMF.toMeasure

instance priorGaussian_probability : IsProbabilityMeasure priorGaussian := by
  dsimp [priorGaussian]
  infer_instance

instance posteriorGaussian_probability : IsProbabilityMeasure posteriorGaussian := by
  dsimp [posteriorGaussian]
  infer_instance

instance boolMeasure_probability : IsProbabilityMeasure boolMeasure := by
  dsimp [boolMeasure]
  infer_instance

def boolKernel : Kernel GaussianCoordinate Bool :=
  Kernel.const GaussianCoordinate boolMeasure

instance boolKernel_markov : IsMarkovKernel boolKernel := by
  dsimp [boolKernel]
  infer_instance

def prior : Measure Hypothesis := priorGaussian ⊗ₘ boolKernel

def posterior : Measure Hypothesis := posteriorGaussian ⊗ₘ boolKernel

instance prior_probability : IsProbabilityMeasure prior := by
  dsimp [prior, priorGaussian, boolKernel, boolMeasure]
  infer_instance

instance posterior_probability : IsProbabilityMeasure posterior := by
  dsimp [posterior, posteriorGaussian, boolKernel, boolMeasure]
  infer_instance

instance posteriorGaussian_nullSingleton : NullSingletonClass posteriorGaussian := by
  dsimp [posteriorGaussian, sphericalGaussianMeasure, diagonalGaussianMeasure]
  infer_instance

instance posterior_nullSingleton : NullSingletonClass posterior := by
  rw [posterior, boolKernel, Measure.compProd_const]
  infer_instance

/-- Every finite set of hypotheses has posterior mass zero. -/
theorem posterior_finite_set_mass_zero (s : Finset Hypothesis) :
    posterior s = 0 := by
  exact s.measure_zero posterior

theorem posterior_absolutelyContinuous : posterior ≪ prior := by
  exact (sphericalGaussianMeasure_absolutelyContinuous
    posteriorGaussianParams priorGaussianParams).compProd_left boolKernel

theorem posterior_llr_integrable : Integrable (llr posterior prior) posterior := by
  have hac := posterior_absolutelyContinuous
  apply (InformationTheory.integrable_llr_compProd_iff hac).2
  constructor
  · exact integrable_llr_diagonalGaussianMeasure
      posteriorGaussianParams.toDiagonal priorGaussianParams.toDiagonal
  · rw [integrable_congr (llr_self _)]
    exact integrable_zero _ _ _

/-- The unchanged Boolean kernel adds nothing to the Gaussian
Kullback-Leibler term. -/
theorem posterior_kl_eq :
    (InformationTheory.klDiv posterior prior).toReal = (1 : ℝ) / 32 := by
  rw [posterior, prior, InformationTheory.klDiv_compProd_left,
    posteriorGaussian, priorGaussian,
    sphericalGaussianMeasure_klDiv_toReal_eq,
    sphericalGaussianKL_eq_closedForm]
  norm_num [posteriorGaussianParams, priorGaussianParams,
    squaredMeanDistance, sphericalGaussianKLClosedForm]

/-! ### Squared loss with real-valued observations -/

/-- Flip the Boolean coordinate when the Gaussian coordinate is negative. -/
def prediction (theta : Hypothesis) : Bool :=
  if 0 ≤ theta.1 0 then theta.2 else !theta.2

/-- The predicted value, `1` or `0`. -/
def predictedValue (theta : Hypothesis) : ℝ :=
  if prediction theta then 1 else 0

/-- Squared error of the predicted value against an observation in `[0,1]`. -/
def squaredLoss (theta : Hypothesis) (z : I) : ℝ :=
  (predictedValue theta - (z : ℝ)) ^ 2

theorem prediction_measurable : Measurable prediction := by
  have hsign : MeasurableSet {theta : Hypothesis | 0 ≤ theta.1 0} :=
    measurableSet_le measurable_const
      ((measurable_pi_apply 0).comp measurable_fst)
  have hnot : Measurable (fun theta : Hypothesis ↦ !theta.2) :=
    (measurable_of_finite (fun b : Bool ↦ !b)).comp measurable_snd
  exact Measurable.ite hsign measurable_snd hnot

theorem predictedValue_measurable : Measurable predictedValue := by
  have hout : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) :=
    measurable_of_finite _
  exact hout.comp prediction_measurable

theorem squaredLoss_measurable_uncurry :
    Measurable (Function.uncurry squaredLoss) := by
  have hfst : Measurable (fun p : Hypothesis × I ↦ predictedValue p.1) :=
    predictedValue_measurable.comp measurable_fst
  have hsnd : Measurable (fun p : Hypothesis × I ↦ ((p.2 : I) : ℝ)) :=
    measurable_subtype_coe.comp measurable_snd
  exact (hfst.sub hsnd).pow_const 2

theorem predictedValue_mem_Icc (theta : Hypothesis) :
    predictedValue theta ∈ Set.Icc (0 : ℝ) 1 := by
  unfold predictedValue
  split <;> norm_num

theorem squaredLoss_mem_Icc (theta : Hypothesis) (z : I) :
    squaredLoss theta z ∈ Set.Icc (0 : ℝ) 1 := by
  have hc := predictedValue_mem_Icc theta
  have hz := z.2
  unfold squaredLoss
  exact ⟨sq_nonneg _, by nlinarith [hc.1, hc.2, hz.1, hz.2]⟩

/-- For every hypothesis the loss attains both zero and one. -/
theorem squaredLoss_attains_endpoints (theta : Hypothesis) :
    squaredLoss theta (if prediction theta then 1 else 0) = 0 ∧
      squaredLoss theta (if prediction theta then 0 else 1) = 1 := by
  cases h : prediction theta <;> simp [squaredLoss, predictedValue, h]

/-- The loss takes a value strictly between zero and one, so it is not a
zero-one loss. -/
theorem squaredLoss_half (theta : Hypothesis) :
    squaredLoss theta ⟨1 / 2, by norm_num, by norm_num⟩ = 1 / 4 := by
  cases h : prediction theta <;> norm_num [squaredLoss, predictedValue, h]

/-- The two Boolean values predict `0` and `1`. -/
theorem twoBool_squaredLoss_add (g : GaussianCoordinate) (z : I) :
    squaredLoss (g, true) z + squaredLoss (g, false) z =
      (z : ℝ) ^ 2 + (1 - (z : ℝ)) ^ 2 := by
  by_cases hg : 0 ≤ g 0
  · simp [squaredLoss, predictedValue, prediction, hg]
    ring
  · simp [squaredLoss, predictedValue, prediction, hg]

theorem twoBool_sampleMean_add_le_one {n : ℕ} (hn : 0 < n)
    (g : GaussianCoordinate) (S : Fin n → I) :
    sampleMean (fun k ↦ squaredLoss (g, true) (S k)) +
      sampleMean (fun k ↦ squaredLoss (g, false) (S k)) ≤ 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sampleMean
  rw [← add_div, ← Finset.sum_add_distrib, div_le_one hnR]
  calc
    (∑ k : Fin n, (squaredLoss (g, true) (S k) + squaredLoss (g, false) (S k))) ≤
        ∑ _k : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [twoBool_squaredLoss_add]
      have hz := (S k).2
      nlinarith [hz.1, hz.2]
    _ = n := by simp

/-- Conditional on the Gaussian coordinate, fair Boolean mixing gives an
empirical risk of at most `1/2`. -/
theorem boolIntegral_sampleMean_le_half {n : ℕ} (hn : 0 < n)
    (g : GaussianCoordinate) (S : Fin n → I) :
    (∫ b, sampleMean (fun k ↦ squaredLoss (g, b) (S k)) ∂boolMeasure) ≤
      (1 : ℝ) / 2 := by
  rw [boolMeasure, boolPMF_isPMF.integral_toPMF_eq_sum]
  simp only [Fintype.sum_bool, boolPMF]
  have hsum := twoBool_sampleMean_add_le_one hn g S
  linarith

theorem sampleMean_squaredLoss_mem_Icc {n : ℕ} (hn : 0 < n)
    (theta : Hypothesis) (S : Fin n → I) :
    sampleMean (fun k ↦ squaredLoss theta (S k)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold sampleMean
  constructor
  · exact div_nonneg
      (Finset.sum_nonneg fun k _ ↦ (squaredLoss_mem_Icc theta (S k)).1) hnR.le
  · rw [div_le_one hnR]
    calc
      (∑ k : Fin n, squaredLoss theta (S k)) ≤ ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (squaredLoss_mem_Icc theta (S k)).2
      _ = n := by simp

/-- The posterior's empirical risk is at most `1/2` on every nonempty sample,
whatever the observed path. -/
theorem posterior_sampleMean_le_half {n : ℕ} (hn : 0 < n) (S : Fin n → I) :
    (∫ theta, sampleMean (fun k ↦ squaredLoss theta (S k)) ∂posterior) ≤
      (1 : ℝ) / 2 := by
  let f : Hypothesis → ℝ := fun theta ↦
    sampleMean (fun k ↦ squaredLoss theta (S k))
  have hsection (z : I) : Measurable (fun theta : Hypothesis ↦ squaredLoss theta z) :=
    (predictedValue_measurable.sub measurable_const).pow_const 2
  have hf_meas : Measurable f := by
    unfold f sampleMean
    exact (Finset.measurable_sum _ fun k _ ↦ hsection (S k)).div_const _
  have hf_mem (theta : Hypothesis) : f theta ∈ Set.Icc (0 : ℝ) 1 :=
    sampleMean_squaredLoss_mem_Icc hn theta S
  have hf_int : Integrable f posterior := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
    exact Filter.Eventually.of_forall fun theta ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_mem theta).1]
      exact (hf_mem theta).2
  change (∫ theta, f theta ∂posterior) ≤ (1 : ℝ) / 2
  rw [posterior, Measure.integral_compProd hf_int]
  simp only [boolKernel, Kernel.const_apply]
  calc
    (∫ g, ∫ b, f (g, b) ∂boolMeasure ∂posteriorGaussian) ≤
        ∫ _g, (1 : ℝ) / 2 ∂posteriorGaussian := by
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun g ↦
          integral_nonneg fun b ↦ (hf_mem (g, b)).1)
        (integrable_const _)
        (Filter.Eventually.of_forall fun g ↦
          boolIntegral_sampleMean_le_half hn g S)
    _ = (1 : ℝ) / 2 := by simp

/-- The posterior average of the Bessel variances of the first `n` losses lies
in `[0,1/2]`. -/
theorem posterior_besselVariance_mem_Icc {n : ℕ} (hn : 2 ≤ n) (x : ℕ → I) :
    (∫ theta, sampleVarianceBessel
        (fun k : Fin n ↦ squaredLoss theta (natSamplePrefix n x k))
      ∂posterior) ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ) :=
  integral_prefixBesselVariance_mem_Icc
    posterior hn le_rfl squaredLoss_measurable_uncurry squaredLoss_mem_Icc
    (natSamplePrefix n x)

/-! ### Numerical endpoint -/

/-- A rational ceiling for the complexity term, sufficient for the check. -/
theorem complexity_lt_17640 :
    continuousInfiniteEmpiricalBernsteinComplexity
        1048576 (1 / 2 : ℝ) prior posterior < 17640 := by
  rw [continuousInfiniteEmpiricalBernsteinComplexity, posterior_kl_eq]
  norm_num [Nat.log]
  have hlog := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 17640 by norm_num)
  linarith

/-- Even at the Bessel-variance cap `1/2`, the whole correction is strictly
below `1/2`. -/
theorem numericalCorrection_lt_half
    {V : ℝ} (hV : V ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    (5 / 2 : ℝ) * Real.sqrt
        (V * continuousInfiniteEmpiricalBernsteinComplexity
          1048576 (1 / 2 : ℝ) prior posterior / 1048576) +
      5 * continuousInfiniteEmpiricalBernsteinComplexity
          1048576 (1 / 2 : ℝ) prior posterior / 1048576 < 1 / 2 := by
  let L := continuousInfiniteEmpiricalBernsteinComplexity
    1048576 (1 / 2 : ℝ) prior posterior
  have hLpos : 0 < L :=
    continuousInfiniteEmpiricalBernsteinComplexity_pos
      (by norm_num) (by norm_num) (by norm_num) prior posterior
  have hL : L < 17640 := complexity_lt_17640
  have hsarg : V * L / 1048576 < (1 : ℝ) / 100 := by
    have hmul : V * L ≤ (1 / 2 : ℝ) * L :=
      mul_le_mul_of_nonneg_right hV.2 hLpos.le
    calc
      V * L / 1048576 ≤ ((1 / 2 : ℝ) * L) / 1048576 :=
        div_le_div_of_nonneg_right hmul (by norm_num)
      _ < ((1 / 2 : ℝ) * 17640) / 1048576 := by
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hL (by norm_num)) (by norm_num)
      _ < (1 : ℝ) / 100 := by norm_num
  have hsarg_nonneg : 0 ≤ V * L / 1048576 :=
    div_nonneg (mul_nonneg hV.1 hLpos.le) (by norm_num)
  have hsqrt : Real.sqrt (V * L / 1048576) < (1 : ℝ) / 10 := by
    rw [Real.sqrt_lt hsarg_nonneg (by norm_num)]
    norm_num
    exact hsarg
  have hlinear : 5 * L / 1048576 < (1 : ℝ) / 10 := by
    calc
      5 * L / 1048576 < 5 * 17640 / 1048576 := by
        exact div_lt_div_of_pos_right
          (mul_lt_mul_of_pos_left hL (by norm_num)) (by norm_num)
      _ < (1 : ℝ) / 10 := by norm_num
  change (5 / 2 : ℝ) * Real.sqrt (V * L / 1048576) +
      5 * L / 1048576 < 1 / 2
  nlinarith

/-- Numerical receipt for real-valued observations.

For every probability measure `mu` on the unit interval, one event of mass at
most `1/2` controls the shifted-Gaussian product posterior.  Off it, at
`n = 2^20`, the population risk is below the right-hand side of the theorem,
and that right-hand side is strictly below one. -/
theorem realObservation_nonVacuous_receipt
    (mu : Measure I) [IsProbabilityMeasure mu] :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal (1 / 2 : ℝ) ∧
      ∀ x, x ∉ E →
        let S := natSamplePrefix 1048576 x
        let empirical :=
          ∫ theta, sampleMean (fun k ↦ squaredLoss theta (S k)) ∂posterior
        let correction :=
          (5 / 2 : ℝ) * Real.sqrt
            ((∫ theta, sampleVarianceBessel
                (fun k ↦ squaredLoss theta (S k)) ∂posterior) *
              continuousInfiniteEmpiricalBernsteinComplexity
                1048576 (1 / 2 : ℝ) prior posterior / 1048576) +
          5 * continuousInfiniteEmpiricalBernsteinComplexity
              1048576 (1 / 2 : ℝ) prior posterior / 1048576
        (∫ theta, (∫ z, squaredLoss theta z ∂mu) ∂posterior) <
            empirical + correction ∧
          empirical + correction < 1 := by
  obtain ⟨E, hEmeas, hEmass, hE⟩ :=
    exists_generalInfiniteEmpiricalBernstein_event
      mu prior squaredLoss_measurable_uncurry squaredLoss_mem_Icc
      (delta := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  refine ⟨E, hEmeas, hEmass, ?_⟩
  intro x hx
  dsimp only
  have hbound := hE x hx 1048576 (by norm_num) posterior inferInstance
    posterior_absolutelyContinuous posterior_llr_integrable
  have hV := posterior_besselVariance_mem_Icc (n := 1048576) (by norm_num) x
  have hcorrection := numericalCorrection_lt_half hV
  have hempirical := posterior_sampleMean_le_half (n := 1048576) (by norm_num)
    (natSamplePrefix 1048576 x)
  exact ⟨by simpa [add_assoc] using hbound, by linarith⟩

/-- The receipt for uniform observations on the unit interval, a law with no
atoms. -/
theorem uniformObservation_nonVacuous_receipt :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure I)) E ≤
        ENNReal.ofReal (1 / 2 : ℝ) ∧
      ∀ x, x ∉ E →
        let S := natSamplePrefix 1048576 x
        let empirical :=
          ∫ theta, sampleMean (fun k ↦ squaredLoss theta (S k)) ∂posterior
        let correction :=
          (5 / 2 : ℝ) * Real.sqrt
            ((∫ theta, sampleVarianceBessel
                (fun k ↦ squaredLoss theta (S k)) ∂posterior) *
              continuousInfiniteEmpiricalBernsteinComplexity
                1048576 (1 / 2 : ℝ) prior posterior / 1048576) +
          5 * continuousInfiniteEmpiricalBernsteinComplexity
              1048576 (1 / 2 : ℝ) prior posterior / 1048576
        (∫ theta, (∫ z, squaredLoss theta z ∂volume) ∂posterior) <
            empirical + correction ∧
          empirical + correction < 1 :=
  realObservation_nonVacuous_receipt volume

/-- Some path lies off the exceptional event of the receipt, and the event
carries the receipt inequalities.  The statement is existential; no
particular path is claimed to lie off the event. -/
theorem realObservation_goodPath_exists
    (mu : Measure I) [IsProbabilityMeasure mu] :
    ∃ E : Set (ℕ → I),
      MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ mu) E ≤ ENNReal.ofReal (1 / 2 : ℝ) ∧
      (∀ x, x ∉ E →
        let S := natSamplePrefix 1048576 x
        let empirical :=
          ∫ theta, sampleMean (fun k ↦ squaredLoss theta (S k)) ∂posterior
        let correction :=
          (5 / 2 : ℝ) * Real.sqrt
            ((∫ theta, sampleVarianceBessel
                (fun k ↦ squaredLoss theta (S k)) ∂posterior) *
              continuousInfiniteEmpiricalBernsteinComplexity
                1048576 (1 / 2 : ℝ) prior posterior / 1048576) +
          5 * continuousInfiniteEmpiricalBernsteinComplexity
              1048576 (1 / 2 : ℝ) prior posterior / 1048576
        (∫ theta, (∫ z, squaredLoss theta z ∂mu) ∂posterior) <
            empirical + correction ∧
          empirical + correction < 1) ∧
      ∃ x : ℕ → I, x ∉ E := by
  obtain ⟨E, hEmeas, hmass, hrec⟩ := realObservation_nonVacuous_receipt mu
  refine ⟨E, hEmeas, hmass, hrec, ?_⟩
  by_contra h
  push Not at h
  have h_univ : E = Set.univ := by
    ext x
    simp [h x]
  rw [h_univ] at hmass
  norm_num at hmass

end

end FormalSLT.Examples.CheckGeneralObservationInfiniteEmpiricalBernsteinWitness

open FormalSLT.Examples.CheckGeneralObservationInfiniteEmpiricalBernsteinWitness

#check @realObservation_nonVacuous_receipt
#check @uniformObservation_nonVacuous_receipt

#print axioms posterior_finite_set_mass_zero
#print axioms posterior_absolutelyContinuous
#print axioms posterior_llr_integrable
#print axioms posterior_kl_eq
#print axioms squaredLoss_measurable_uncurry
#print axioms squaredLoss_mem_Icc
#print axioms squaredLoss_attains_endpoints
#print axioms squaredLoss_half
#print axioms twoBool_squaredLoss_add
#print axioms twoBool_sampleMean_add_le_one
#print axioms boolIntegral_sampleMean_le_half
#print axioms sampleMean_squaredLoss_mem_Icc
#print axioms posterior_sampleMean_le_half
#print axioms posterior_besselVariance_mem_Icc
#print axioms complexity_lt_17640
#print axioms numericalCorrection_lt_half
#print axioms realObservation_nonVacuous_receipt
#print axioms uniformObservation_nonVacuous_receipt
#print axioms realObservation_goodPath_exists
