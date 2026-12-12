"""Exact pairwise Brier certificates for convex combinations of binary forecasts."""

from __future__ import annotations

from collections import Counter
from collections.abc import Callable, Iterable
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement

from formalslt_brier_tabular import ceil_to_grid, sha256_bytes
from formalslt_iid_risk import (
    ENSEMBLE_PROFILE, GRID, LogWitness, Protocol, common_scale, finish_proof, lit,
    log_proof, prediction_rows, sqrt_up,
)


@dataclass(frozen=True)
class Pair:
    bins: Counter[int]
    first: int
    second: int
    mean: Fraction
    root: Fraction
    upper: Fraction


def score_pair(counts: Counter[Fraction], scale: int, n: int, penalty: Fraction) -> Pair:
    bins = Counter({int(value * scale ** 2): count for value, count in counts.items()})
    first = sum(v * c for v, c in bins.items())
    second = sum(v * v * c for v, c in bins.items())
    mean = Fraction(first, n * scale ** 2)
    variance = (Fraction(second, scale ** 4) - n * mean ** 2) / (n - 1)
    root = sqrt_up(variance * penalty / n)
    upper = ceil_to_grid(mean + Fraction(5, 2) * root + 5 * penalty / n, GRID)
    return Pair(bins, first, second, mean, root, upper)


def best_blend(a: Fraction, cross: Fraction, b: Fraction) -> tuple[Fraction, Fraction]:
    """Minimize a*x² + 2*cross*x*(1-x) + b*(1-x)² over the closed unit interval."""
    curvature = a - 2 * cross + b
    if curvature <= 0:
        x = Fraction(int(a <= b))
    else:
        x = min(Fraction(1), max(Fraction(0), (b - cross) / curvature))
    return x, 1 - x


def analyze_ensemble(raw: bytes, spec: Protocol) -> tuple[dict, str]:
    k = len(spec.models)
    histograms = {ij: Counter() for ij in combinations_with_replacement(range(k), 2)}
    scale = spec.scale or 1
    n = 0
    for y, forecasts in prediction_rows(raw, spec):
        n += 1
        for q in forecasts:
            scale = common_scale(scale, q.denominator)
        errors = [abs(q - y) for q in forecasts]
        for (i, j), hist in histograms.items():
            hist[errors[i] * errors[j]] += 1

    epoch = n.bit_length() - 1
    catalog = LogWitness.for_ratio(Fraction(k * k))
    confidence = LogWitness.for_ratio(epoch * (epoch + 1) ** 2 / spec.delta)
    penalty = catalog.upper + confidence.upper
    pairs = {ij: score_pair(hist, scale, n, penalty) for ij, hist in histograms.items()}
    if spec.optimize:
        weights = best_blend(pairs[0, 0].upper, pairs[0, 1].upper, pairs[1, 1].upper)
    else:
        weights = spec.weights
    if weights is None:
        raise ValueError("missing ensemble weights")

    def combine(metric: Callable[[Pair], Fraction]) -> Fraction:
        return sum((1 if i == j else 2) * weights[i] * weights[j] * metric(pair)
                   for (i, j), pair in pairs.items())

    mean = combine(lambda pair: pair.mean)
    cap = ceil_to_grid(combine(lambda pair: pair.upper), GRID)
    protocol = spec.encode()
    protocol.update(weights=list(map(str, weights)),
                    weighting="minimize-anytime-upper" if spec.optimize else "supplied")
    report = dict(profile=ENSEMBLE_PROFILE, protocol=protocol, rows=n, input_sha256=sha256_bytes(raw),
                  mean_brier=str(mean), anytime_upper=str(cap),
                  model_mean_brier={name: str(pairs[i, i].mean) for i, name in enumerate(spec.models)},
                  model_anytime_upper={name: str(pairs[i, i].upper) for i, name in enumerate(spec.models)})
    proof = lean_source(n, scale, pairs, weights, spec.delta, catalog, confidence, mean, cap)
    names = ["observed", "anytimeCertified"]
    if spec.optimize:
        proof += """
theorem optimal (v : Fin 2 → ℝ) (hv : IsPMF v) :
    combine weights upper ≤ combine v upper := by
  apply optimal_two pmf (by norm_num [upper]) _ v hv
  norm_num [weights, upper]
"""
        names.append("optimal")
    if spec.fixed_horizon is not None:
        fixed_log = LogWitness.for_ratio(2 * k * k / spec.delta)
        t = sqrt_up(fixed_log.upper / (2 * n))
        fixed = ceil_to_grid(mean + t, GRID)
        report["fixed_hoeffding_upper"] = str(fixed)
        proof += fixed_source(n, k, scale, spec.delta, fixed_log, t, fixed)
        names.append("fixedCertified")
    return report, finish_proof(proof, names)


def vector(entries: Iterable[str]) -> str:
    return "![" + ", ".join(entries) + "]"


def lean_source(
    n: int, scale: int, pairs: dict[tuple[int, int], Pair], weights: tuple[Fraction, ...],
    delta: Fraction, catalog: LogWitness, confidence: LogWitness, mean: Fraction, cap: Fraction,
) -> str:
    k = len(weights)
    epoch = n.bit_length() - 1
    complexity = lit(catalog.upper + confidence.upper)
    definitions = []
    for (i, j), pair in pairs.items():
        name = f"p{i}_{j}"
        entries = [f"({value}, {count})" for value, count in sorted(pair.bins.items())]
        chunks = []
        for start in range(0, len(entries), 32):
            chunk = f"{name}_{start}"
            definitions.append(f"def {chunk} : PairBins := [{', '.join(entries[start:start + 32])}]")
            chunks.append(chunk)
        definitions.append(f"def {name} : PairBins := [{', '.join(chunks)}].flatten")

    def matrix(name: str, typ: str, entry: Callable[[int, int], str]) -> None:
        rows = [vector(entry(min(i, j), max(i, j)) for j in range(k)) for i in range(k)]
        definitions.append(f"def {name} : Fin {k} → Fin {k} → {typ} := {vector(rows)}")

    matrix("table", "PairBins", lambda i, j: f"p{i}_{j}")
    matrix("first", "ℕ", lambda i, j: str(pairs[i, j].first))
    matrix("second", "ℕ", lambda i, j: str(pairs[i, j].second))
    matrix("roots", "ℝ", lambda i, j: lit(pairs[i, j].root))
    matrix("upper", "ℝ", lambda i, j: lit(pairs[i, j].upper))
    data = "\n".join(definitions)
    return f"""import FormalSLT.Applications.EnsembleBrierRisk
open MeasureTheory FormalSLT.Applications FormalSLT.Applications.EnsembleBrierRisk
open FormalSLT.PACBayesKL
open FormalSLT.Applications.IidBrierRiskCertificate (Observation columnMean columnVariance
  penalty log_le_witness endpoint_le)
namespace Receipt
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
{data}
def weights : Fin {k} → ℝ := {vector(map(lit, weights))}

theorem pmf : IsPMF weights := by
  constructor
  · intro i
    fin_cases i <;> norm_num [weights]
  · norm_num [weights, Fin.sum_univ_succ]

theorem moments (i j : Fin {k}) : Valid {n} {scale} (table i j) ∧
    moment 1 (table i j) = first i j ∧ moment 2 (table i j) = second i j := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem empirical :
    combine weights (fun i j ↦ columnMean {n} {scale} (moment 1 (table i j))) = {lit(mean)} := by
  simp_rw [fun i j ↦ (moments i j).2.1]
  norm_num [combine, columnMean, first, weights, Fin.sum_univ_succ]

theorem observed (x : Fin {n} → Observation {k}) (h : Matches x {scale} table) :
    FormalSLT.Statistics.sampleMean (fun a ↦ blendLoss weights (x a)) = {lit(mean)} :=
  (blend_sample_mean (by decide) h pmf).trans empirical

theorem bounds (i j : Fin {k}) : PairBound {k} {n} {scale} (table i j) {lit(delta)} (upper i j) := by
  have hk : Real.log {k * k} ≤ {lit(catalog.upper)} := by
    {log_proof(catalog)}
  have hepoch : Nat.log 2 {n} = {epoch} := by decide +kernel
  have hc : Real.log (({epoch} : ℝ) * ({epoch} + 1) ^ 2 / {lit(delta)}) ≤ {lit(confidence.upper)} := by
    {log_proof(confidence)}
  have hL : penalty ({k} * {k}) {n} {lit(delta)} ≤ {complexity} := by
    unfold penalty
    rw [hepoch]
    norm_num only [Nat.cast_ofNat, Nat.cast_mul] at *
    norm_num at hk hc ⊢
    linarith
  unfold PairBound
  rw [(moments i j).2.1, (moments i j).2.2]
  apply endpoint_le (U := {complexity}) (s := roots i j) (by decide) _ hL
  all_goals fin_cases i <;> fin_cases j <;>
    norm_num [columnMean, columnVariance, first, second, roots, upper]

theorem anytimeCertified (μ : Measure (Observation {k})) [IsProbabilityMeasure μ] :
    ∃ E : Set (ℕ → Observation {k}), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal {lit(delta)} ∧
      ∀ x ∉ E, Matches (fun a : Fin {n} ↦ x a) {scale} table →
        (∫ z, blendLoss weights z ∂μ) ≤ {lit(cap)} := by
  obtain ⟨E, hm, hp, hg⟩ := anytime_blend_event μ (δ := {lit(delta)}) (by norm_num) (by norm_num)
  refine ⟨E, hm, hp, fun x hx h ↦ (hg x hx {n} (by decide) _ _ h upper bounds weights pmf).trans ?_⟩
  norm_num [combine, upper, weights, Fin.sum_univ_succ]
"""


def fixed_source(
    n: int, k: int, scale: int, delta: Fraction, log: LogWitness, t: Fraction, cap: Fraction,
) -> str:
    return f"""
theorem fixedCertified (μ : Measure (Observation {k})) [IsProbabilityMeasure μ] :
    ∃ E : Set (Fin {n} → Observation {k}), MeasurableSet E ∧
      Measure.pi (fun _ : Fin {n} ↦ μ) E ≤ ENNReal.ofReal {lit(delta)} ∧
      ∀ x ∉ E, Matches x {scale} table → (∫ z, blendLoss weights z ∂μ) ≤ {lit(cap)} := by
  have hl : Real.log (2 * {k * k} / {lit(delta)}) ≤ {lit(log.upper)} := by
    {log_proof(log)}
  obtain ⟨E, hm, hp, hg⟩ := fixed_blend_event (n := {n}) (by decide) μ
    (δ := {lit(delta)}) (t := {lit(t)}) (by norm_num) (by norm_num)
    (by norm_num at hl ⊢; exact hl.trans (by norm_num))
  refine ⟨E, hm, hp, fun x hx h ↦ (hg x hx _ _ h weights pmf).trans ?_⟩
  rw [empirical]
  norm_num
"""
