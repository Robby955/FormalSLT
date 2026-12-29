/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/
import FormalSLT.Applications.QuarterBrier
import FormalSLT.PACBayes.FiniteTilt
import FormalSLT.PACBayes.PairPosterior

/-! # A quarter tilt for convex blends with a product posterior

Use one posterior over the ordered pairs, with mass wᵢwⱼ. The diagonal prior
and an entropy inequality reduce the complexity term for *every* such posterior.
The quadratic coefficients are not individual confidence bounds on cross losses.
Only their weighted sum has that interpretation. The tilt is still 1/4.
-/

namespace FormalSLT.Applications.ProductBrier

open MeasureTheory FormalSLT.PACBayesKL FormalSLT.PACBayes
open FormalSLT.AnytimeValid FormalSLT.Statistics FormalSLT.Statistics.ClassicalEstimation
open VerifiedBrierRows VerifiedBrierInput VerifiedBrierRisk VerifiedBrierChecker
open VerifiedBrierEndpoint IidBrierRiskCertificate EnsembleBrierRisk

/-- The second ceiling gives a direct comparison even if the log approximation
is not monotone at a dyadic boundary. Both terms majorize the true complexity. -/
def complexity (K : ℕ) : ℚ :=
  min (SharpLog.logBound (((K * (K + 15) : ℕ) : ℚ) / 16))
    (SharpLog.logBound (K * K : ℕ))

/-- Certified ceiling on ψ(1/4)/(1/4), replacing the relaxation 1/6. -/
def coefficient : ℚ := 4 * SharpLog.logBound (4/3) - 1

/-- K is the original number of forecasts. The generic checker also passes
the ordered-pair count, which is redundant here. -/
def endpoint (K : ℕ) : Endpoint := fun _ n scale first second δ ↦
  roundUp (mean n scale first +
    4 * (complexity K + SharpLog.logBound (1 / δ)) / n +
    coefficient * (variance n scale first second + (2 + SharpLog.logBound n) / (4 * n)))

theorem coefficient_bounds :
    forwardEmpiricalBernsteinPsi (1/4) / (1/4) ≤ (coefficient : ℝ) ∧
      coefficient < 1/6 := by
  have h := SharpLog.logBound_sound (4/3) (by norm_num)
  push_cast at h
  constructor
  · unfold coefficient forwardEmpiricalBernsteinPsi
    rw [show (1 : ℝ) - 1/4 = (4/3)⁻¹ by norm_num, Real.log_inv]
    push_cast
    linarith
  · decide +kernel

private theorem complexity_sound {K : ℕ} (hk : 0 < K) :
    Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) ≤ (complexity K : ℝ) := by
  unfold complexity
  rw [Rat.cast_min]
  refine le_min ?_ ?_
  · simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
      SharpLog.logBound_sound (((K * (K + 15) : ℕ) : ℚ) / 16) (by positivity)
  · have he : ((K * (K + 15) : ℕ) : ℝ) / 16 ≤ (↑(K * K : ℕ) : ℝ) := by
      have hu : 1 ≤ (K : ℝ) := by exact_mod_cast hk
      push_cast
      nlinarith
    apply (Real.log_le_log (by positivity) he).trans
    simpa only [Rat.cast_natCast] using SharpLog.logBound_sound (K * K : ℕ) (by positivity)

private theorem round_mono {x y : ℚ} (h : x ≤ y) : roundUp x ≤ roundUp y := by
  unfold roundUp
  gcongr

/-- Every rounded coefficient improves weakly, including at exact grid ties. -/
theorem endpoint_le_quarter (K n scale first second : ℕ) (δ : ℚ) (hn : 2 ≤ n) :
    endpoint K (K*K) n scale first second δ ≤
      QuarterBrier.endpoint (K*K) n scale first second δ := by
  have hn' : 1 ≤ (n : ℚ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ SharpLog.logBound n := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    exact (Real.log_nonneg (by exact_mod_cast hn')).trans (SharpLog.logBound_sound n (by linarith))
  have hv : 0 ≤ variance n scale first second := le_max_left _ _
  have hc : complexity K ≤ SharpLog.logBound (K * K : ℕ) := min_le_right _ _
  apply round_mono
  rw [show ∀ a : ℚ, a / 6 = 1 / 6 * a from fun a ↦ by ring]
  have := coefficient_bounds.2.le
  gcongr

variable {K scale : ℕ}

/-- The comparison survives both levels of upward rounding for the same weights. -/
theorem pool_le_quarter (rs : List (Row K scale)) (δ : ℚ) (hn : 2 ≤ rs.length)
    {w : Fin K → ℚ} (hw : ∀ i, 0 ≤ w i) :
    roundUp (pool w (fun i j ↦ pairUpper rs δ i j (endpoint K))) ≤
      roundUp (pool w (fun i j ↦ pairUpper rs δ i j QuarterBrier.endpoint)) := by
  apply round_mono
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (endpoint_le_quarter _ _ _ _ _ _ hn) (mul_nonneg (hw i) (hw j))

/-- Even if the optimizer changes the weights, the new certified minimum is
no larger than *any* old quarter-tilt blend bound on the same input. -/
theorem optimal_le_quarter (rs : List (Row 2 scale)) (δ : ℚ) (c b : Blend 2)
    (hc : checkOptimal rs δ c (endpoint 2) = true)
    (hb : checkBlend rs δ b QuarterBrier.endpoint = true) : c.upper ≤ b.upper := by
  obtain ⟨h, opt⟩ := optimal_sound rs δ c hc
  have hopt := opt b.pmf (pmf_ok hb)
  obtain ⟨_, _, _, _, _, _, _, ec⟩ := of_decide_eq_true h
  obtain ⟨_, hn, _, _, hw, _, _, eb⟩ := of_decide_eq_true hb
  rw [ec, eb]
  refine le_trans (round_mono ?_) (pool_le_quarter rs δ hn hw)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [pool_eq, pool_eq]
  exact hopt

private theorem entry_le (K n scale first second : ℕ) (δ : ℚ)
    (hk : 0 < K) (hn : 2 ≤ n) (hd : 0 < δ) (hv : 0 ≤ columnVariance n scale first second) :
    columnMean n scale first +
      (Real.log (((K * (K + 15) : ℕ) : ℝ) / 16) + Real.log (1 / δ)) / ((n : ℝ) * (1/4)) +
      forwardEmpiricalBernsteinPsi (1/4) / (1/4) *
        (columnVariance n scale first second + (2 + Real.log n) / (4 * n)) ≤
          (endpoint K (K*K) n scale first second δ : ℝ) := by
  have hn' : 0 < n := by omega
  have hdlog := SharpLog.logBound_sound (1 / δ) (by positivity)
  have hnlog := SharpLog.logBound_sound n (by positivity)
  push_cast at hdlog hnlog
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn')
  have hvar : columnVariance n scale first second ≤ (variance n scale first second : ℝ) := by
    simp [variance, columnVariance, mean_eq]
  have hcoeff := coefficient_bounds.1
  have hc := complexity_sound hk
  push_cast at hc
  have hp := forwardEmpiricalBernsteinPsi_nonneg (lam := 1/4) (by norm_num) (by norm_num)
  have hpos : 0 ≤ (coefficient : ℝ) := le_trans (by positivity) hcoeff
  unfold endpoint
  apply le_trans _ (Rat.cast_le (K := ℝ) |>.mpr (le_roundUp _))
  push_cast
  rw [mean_eq, show ∀ a : ℝ, a / ((n : ℝ) * (1/4)) = 4 * a / n from fun a ↦ by
    rw [div_mul_eq_div_div]; ring]
  gcongr

private theorem avg_le {ι : Type*} [Fintype ι] {ρ : ι → ℝ} (hρ : IsPMF ρ)
    {m v u : ι → ℝ} {a b c : ℝ}
    (h : ∀ i, m i + a + b * (v i + c) ≤ u i) :
    posteriorAverage ρ m + a + b * (posteriorAverage ρ v + c) ≤ posteriorAverage ρ u := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    mul_le_mul_of_nonneg_left (h i) (hρ.nonneg i)
  simp only [mul_add, mul_left_comm (ρ _) b, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hρ.sum_one, one_mul] at hs
  unfold posteriorAverage
  simpa only [mul_add] using hs

private theorem avg_eq (w : Fin K → ℝ) (u : Fin K → Fin K → ℝ) :
    posteriorAverage (PairPosterior.product w) (fun p ↦ u p.1 p.2) = combine w u := by
  rw [posteriorAverage, Fintype.sum_prod_type]
  rfl

/-- A single event for every prefix, arbitrary real convex weights and any
matching table of exact integer moments. The posterior is allowed to depend
on the observed stream. Cross terms need no individual coverage claim. -/
theorem blend_event [NeZero K] (μ : Measure (Observation K)) [IsProbabilityMeasure μ]
    (δ : ℚ) (hd : 0 < δ) :
    ∃ E : Set (ℕ → Observation K), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, 2 ≤ n → ∀ scale table,
        Matches (fun a : Fin n ↦ x a) scale table → ∀ w, IsPMF w →
        (∫ z, blendLoss w z ∂μ) < combine w (fun i j ↦
          (endpoint K (K*K) n scale (EnsembleBrierRisk.moment 1 (table i j))
            (EnsembleBrierRisk.moment 2 (table i j)) δ : ℝ)) := by
  obtain ⟨E, he, pe, hg⟩ := FiniteTilt.exists_posterior_event μ pairLoss
    pair_measurable pair_mem (PairPosterior.prior_full K) (lam := 1/4)
    (by norm_num) (by norm_num) (δ := δ) (by exact_mod_cast hd)
  refine ⟨E, he, pe, ?_⟩
  intro x hx n hn scale table ht w hw
  let ρ := PairPosterior.product w
  have hρ := PairPosterior.product_pmf hw
  have h := hg x hx n hn ρ hρ
  have hr : (∫ z, blendLoss w z ∂μ) ≤ posteriorAverage ρ (fun p ↦ ∫ z, pairLoss p z ∂μ) := by
    rw [show posteriorAverage ρ (fun p ↦ ∫ z, pairLoss p z ∂μ) =
      combine w (fun i j ↦ ∫ z, pairLoss (i,j) z ∂μ) from
        avg_eq w (fun i j ↦ ∫ z, pairLoss (i,j) z ∂μ)]
    exact blend_risk_le μ hw fun _ _ ↦ le_rfl
  apply (hr.trans_lt h).trans_le
  rw [← avg_eq]
  refine le_trans (add_le_add_left (add_le_add_right (div_le_div_of_nonneg_right
    (add_le_add_left (PairPosterior.kl_le hw) _) (by positivity)) _) _) ?_
  apply avg_le hρ
  rintro ⟨i,j⟩
  obtain ⟨hm,hv⟩ := statistics (by omega : 0 < n) (ht i j)
  simp only [InfiniteProductMeasureBridge.natSamplePrefix, hm, hv]
  apply entry_le _ _ _ _ _ _ (NeZero.pos K) hn hd
  rw [← hv]
  exact sampleVarianceBessel_nonneg hn _

/-- Under iid sampling, outside one exceptional set of probability at most δ,
every accepted convex blend at every reporting time bounds fresh-row risk. -/
theorem blend_text_sound [NeZero K] (μ : Measure (Row K scale)) [IsProbabilityMeasure μ]
    (hs : 0 < scale) (δ : ℚ) (hd : 0 < δ) (headers : List String) :
    ∃ E : Set (ℕ → Row K scale), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal δ ∧
      ∀ x ∉ E, ∀ n : ℕ, ∀ c : Blend K, ∀ rs : List (Row K scale),
        verify headers (encode headers (prefixRows x n))
          (fun rows ↦ checkBlend rows δ c (endpoint K)) = .ok rs →
        (∫ z, blendLoss c.pmf z ∂(μ.map (observe hs))) < (c.upper : ℝ) := by
  letI : IsProbabilityMeasure (μ.map (observe hs)) :=
    Measure.isProbabilityMeasure_map (measurable_of_finite _).aemeasurable
  obtain ⟨E, hm, hp, hg⟩ := blend_event (μ.map (observe hs)) δ hd
  obtain ⟨hm', hp'⟩ := lift_event μ hs hm hp
  refine ⟨_, hm', hp', ?_⟩
  intro x hx n c _ hcheck
  have h := (verify_prefix hcheck).2
  let rs := prefixRows x n
  have hlen : rs.length = n := List.length_ofFn
  obtain ⟨_, hn, _, _, _, _, _, he⟩ := of_decide_eq_true h
  have hn' : 2 ≤ n := by simpa only [prefixRows, List.length_ofFn] using hn
  have hmatch : Matches (fun a : Fin n ↦ observe hs (x a)) scale (pairs rs) := by
    intro i j
    have hb := pairs_match rs hs i j
    rw [List.ofFn_comp' rs.get (fun r ↦ pairLoss (i, j) (observe hs r)), List.ofFn_get] at hb
    simpa only [rs, prefixRows, List.map_ofFn, Function.comp_def] using hb
  apply (hg (fun t ↦ observe hs (x t)) hx n hn' scale _ hmatch c.pmf (pmf_ok h)).trans_le
  rw [he]
  have hr := Rat.cast_le (K := ℝ) |>.mpr
    (le_roundUp (pool c.weights (fun i j ↦ pairUpper rs δ i j (endpoint K))))
  rw [pool_eq] at hr
  conv_lhs at hr =>
    unfold pairUpper
    rw [hlen]
  exact hr

end FormalSLT.Applications.ProductBrier
