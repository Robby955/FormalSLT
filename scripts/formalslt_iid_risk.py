"""Issue and independently replay a Lean-checked iid Brier risk certificate."""

from __future__ import annotations

import argparse
import csv
import io
import math
import re
import subprocess
import sys
import tempfile
from collections import Counter
from collections.abc import Iterator
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

from formalslt_brier_tabular import canonical_json_bytes, ceil_to_grid, sha256_bytes

ROOT = Path(__file__).resolve().parents[1]
PROFILE = "iid-selected-brier-v1"
ENSEMBLE_PROFILE = "iid-ensemble-brier-v1"
GRID = 1_000_000
Histogram = Counter[tuple[int, int]]


@dataclass(frozen=True)
class Protocol:
    outcome: str
    models: tuple[str, ...]
    delta: Fraction
    scale: int | None
    fixed_horizon: int | None
    weights: tuple[Fraction, ...] | None = None
    optimize: bool = False

    def __post_init__(self) -> None:
        columns = (self.outcome, *self.models)
        if not self.models or not all(columns) or len(set(columns)) != len(columns):
            raise ValueError("specify distinct outcome and model columns and at least one model")
        if not 0 < self.delta < 1:
            raise ValueError("delta must be between zero and one")
        if self.scale is not None and self.scale <= 0:
            raise ValueError("scale must be a positive integer")
        if self.fixed_horizon is not None and self.fixed_horizon < 2:
            raise ValueError("fixed horizon must be at least two")

        if self.optimize and (self.weights is not None or len(self.models) != 2):
            raise ValueError("automatic weighting requires exactly two models and no supplied weights")
        if self.weights is not None:
            if len(self.weights) != len(self.models):
                raise ValueError("supply one weight per model in the same order")
            if any(w < 0 for w in self.weights) or sum(self.weights) != 1:
                raise ValueError("weights must be nonnegative and sum exactly to one")

    def encode(self) -> dict:
        return dict(outcome=self.outcome, models=list(self.models), delta=str(self.delta),
                    scale=self.scale, fixed_horizon=self.fixed_horizon)


def rational(text: str) -> Fraction:
    # Reject enormous powers before Fraction allocates the integers behind them.
    exponent = re.search(r"[eE]([+-]?[\d_]+)$", text.strip())
    if len(text) > 512 or (exponent and abs(int(exponent.group(1))) > 512):
        raise ValueError("numeric input exceeds the certificate precision limit")
    return Fraction(text)


def prediction_rows(raw: bytes, spec: Protocol) -> Iterator[tuple[int, tuple[Fraction, ...]]]:
    """Keep predictions for each observation together until all joint scores are computed."""
    reader = csv.reader(io.StringIO(raw.decode("utf-8-sig"), newline=""), strict=True)
    header = next(reader, [])
    if len(set(header)) != len(header) or not set((spec.outcome, *spec.models)) <= set(header):
        raise ValueError("CSV needs unique headers including the outcome and all model columns")
    yi = header.index(spec.outcome)
    indices = [header.index(name) for name in spec.models]
    n = 0
    for row in reader:
        if len(row) != len(header) or row[yi] not in ("0", "1"):
            raise ValueError(f"invalid field count or binary outcome on CSV line {reader.line_num}")
        y = int(row[yi])
        forecasts = []
        for j in indices:
            try:
                if spec.scale is None:
                    q = rational(row[j])
                else:
                    q = Fraction(int(row[j]), spec.scale)
                if not 0 <= q <= 1:
                    raise ValueError("out of range")
            except (ValueError, ZeroDivisionError) as exc:
                raise ValueError(f"invalid forecast in {header[j]} on CSV line {reader.line_num}") from exc
            forecasts.append(q)
        n += 1
        yield y, tuple(forecasts)
    if n < 2:
        raise ValueError("at least two prediction rows are required")
    if spec.fixed_horizon is not None and n != spec.fixed_horizon:
        raise ValueError(f"predeclared horizon {spec.fixed_horizon} differs from {n} rows")


def common_scale(scale: int, denominator: int) -> int:
    result = math.lcm(scale, denominator)
    if result.bit_length() > 3100:
        raise ValueError("common denominator too large for Lean replay, use a shared --scale")
    return result


def read_predictions(raw: bytes, spec: Protocol) -> tuple[int, list[Histogram]]:
    """Encode rational forecasts exactly on a common integer scale."""
    counts = [Counter() for _ in spec.models]
    scale = spec.scale or 1
    for y, forecasts in prediction_rows(raw, spec):
        for hist, q in zip(counts, forecasts):
            scale = common_scale(scale, q.denominator)
            hist[y, q] += 1
    return scale, [Counter({(y, int(q * scale)): count for (y, q), count in hist.items()})
                   for hist in counts]


@dataclass(frozen=True)
class LogWitness:
    exponent: int
    residual: Fraction

    @classmethod
    def for_ratio(cls, value: Fraction) -> LogWitness:
        if value < 1:
            raise ValueError("expected log argument at least one")
        k = value.numerator.bit_length() - value.denominator.bit_length()
        if 2 ** k > value:
            k -= 1
        return cls(k, value / 2 ** k)

    @property
    def upper(self) -> Fraction:
        return self.exponent * Fraction(7, 10) + self.residual - 1


def sqrt_up(value: Fraction) -> Fraction:
    q = math.isqrt(value.numerator * GRID ** 2 // value.denominator)
    return Fraction(q + (q * q * value.denominator < value.numerator * GRID ** 2), GRID)


def analyze(raw: bytes, spec: Protocol) -> tuple[dict, str]:
    if spec.weights is not None or spec.optimize:
        from formalslt_ensemble import analyze_ensemble
        return analyze_ensemble(raw, spec)
    scale, histograms = read_predictions(raw, spec)
    n = sum(histograms[0].values())
    k = len(spec.models)
    sums = [sum(count * (q - y * scale) ** 2 for (y, q), count in hist.items())
            for hist in histograms]
    selected = min(range(k), key=sums.__getitem__)
    hist = histograms[selected]
    first = sums[selected]
    second = sum(count * (q - y * scale) ** 4 for (y, q), count in hist.items())
    mean = Fraction(first, n * scale ** 2)
    variance = (Fraction(second, scale ** 4) - n * mean ** 2) / (n - 1)
    epoch = n.bit_length() - 1
    catalog = LogWitness.for_ratio(Fraction(k))
    confidence = LogWitness.for_ratio(epoch * (epoch + 1) ** 2 / spec.delta)
    complexity = catalog.upper + confidence.upper
    radius = sqrt_up(variance * complexity / n)
    cap = ceil_to_grid(mean + Fraction(5, 2) * radius + 5 * complexity / n, GRID)
    report = dict(profile=PROFILE, protocol=spec.encode(), input_sha256=sha256_bytes(raw),
                  rows=n, selected_model=spec.models[selected], selected_index=selected,
                  mean_brier=str(mean), bessel_variance=str(variance), anytime_upper=str(cap))
    proof = lean_source(n, k, selected, scale, hist, first, second, spec.delta,
                        epoch, catalog, confidence, radius, cap)
    names = ["anytimeCertified"]
    if spec.fixed_horizon is not None:
        fixed_log = LogWitness.for_ratio(2 * k / spec.delta)
        t = sqrt_up(fixed_log.upper / (2 * n))
        fixed = ceil_to_grid(mean + t, GRID)
        report["fixed_hoeffding_upper"] = str(fixed)
        proof += fixed_source(n, k, selected, scale, spec.delta, fixed_log, t, fixed)
        names.append("fixedCertified")
    return report, finish_proof(proof, names)


def finish_proof(proof: str, names: list[str]) -> str:
    for name in names:
        proof += (f"\n/-- info: 'Receipt.{name}' depends on axioms: "
                  "[propext, Classical.choice, Quot.sound] -/\n"
                  f"#guard_msgs in\n#print axioms {name}\n")
    proof += '\nend\nend Receipt\n'
    return proof


def lit(value: Fraction) -> str:
    """Lean term built only from normalized integers."""
    return f"({value.numerator} / {value.denominator} : ℝ)"


def log_proof(witness: LogWitness) -> str:
    return (f"apply log_le_witness (r := {lit(witness.residual)}) {witness.exponent} "
            "<;> norm_num [CompactHalfTiltBrierCertificate.dyadicLogUpper]")


def lean_source(
    n: int, k: int, selected: int, scale: int, hist: Histogram, first: int, second: int,
    delta: Fraction, epoch: int, catalog: LogWitness, confidence: LogWitness,
    radius: Fraction, cap: Fraction,
) -> str:
    # Chunked syntax keeps parser nesting bounded on large forecast histograms.
    entries = [f"⟨{'true' if y else 'false'}, {q}, {c}⟩" for (y, q), c in sorted(hist.items())]
    chunks = [", ".join(entries[i:i + 32]) for i in range(0, len(entries), 32)]
    definitions = "".join(f"def chunk{i} : List Bin := [{v}]\n" for i, v in enumerate(chunks))
    chunk_list = ", ".join(f"chunk{i}" for i in range(len(chunks)))
    return f"""import FormalSLT.Applications.IidBrierRiskCertificate
open MeasureTheory FormalSLT.Applications FormalSLT.Applications.IidBrierRiskCertificate
namespace Receipt
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
{definitions}
def bins : List Bin := [{chunk_list}].flatten
theorem sampleSize : moment {scale} 0 bins = {n} := by decide +kernel
theorem firstMoment : moment {scale} 1 bins = {first} := by decide +kernel
theorem secondMoment : moment {scale} 2 bins = {second} := by decide +kernel

theorem anytimeNumeric : AnytimeBound {k} {n} {scale} bins {lit(delta)} {lit(cap)} := by
  have hk : Real.log {k} ≤ {lit(catalog.upper)} := by
    {log_proof(catalog)}
  have hepoch : Nat.log 2 {n} = {epoch} := by decide +kernel
  have hc : Real.log (({epoch} : ℝ) * ({epoch} + 1) ^ 2 / {lit(delta)}) ≤ {lit(confidence.upper)} := by
    {log_proof(confidence)}
  have hL : penalty {k} {n} {lit(delta)} ≤ {lit(catalog.upper + confidence.upper)} := by
    unfold penalty
    rw [hepoch]
    push_cast
    linarith
  unfold AnytimeBound
  rw [firstMoment, secondMoment]
  apply endpoint_le (U := {lit(catalog.upper + confidence.upper)}) (s := {lit(radius)})
  all_goals first | exact hL | norm_num [columnMean, columnVariance]

theorem anytimeCertified (μ : Measure (Observation {k})) [IsProbabilityMeasure μ] :
    ∃ E : Set (ℕ → Observation {k}), MeasurableSet E ∧
      Measure.infinitePi (fun _ : ℕ ↦ μ) E ≤ ENNReal.ofReal {lit(delta)} ∧
      ∀ x ∉ E, (List.ofFn (fun j : Fin {n} ↦ brier {selected} (x j))).Perm (losses {scale} bins) →
        (∫ z, brier {selected} z ∂μ) < {lit(cap)} := by
  obtain ⟨E, hm, hp, hg⟩ := anytime_event μ (δ := {lit(delta)}) (by norm_num) (by norm_num)
  exact ⟨E, hm, hp, fun x hx h ↦ hg x hx {n} (by decide) {selected} _ _ _ h anytimeNumeric⟩
"""


def fixed_source(
    n: int, k: int, selected: int, scale: int, delta: Fraction, log: LogWitness,
    t: Fraction, cap: Fraction,
) -> str:
    return f"""
theorem fixedNumeric : FixedBound {k} {n} {scale} bins {lit(delta)} {lit(cap)} := by
  have hl : Real.log (2 * {k} / {lit(delta)}) ≤ {lit(log.upper)} := by
    {log_proof(log)}
  refine ⟨{lit(t)}, by norm_num, hl.trans (by norm_num), ?_⟩
  rw [firstMoment]
  norm_num [columnMean]

theorem fixedCertified (μ : Measure (Observation {k})) [IsProbabilityMeasure μ] :
    ∃ E : Set (Fin {n} → Observation {k}), MeasurableSet E ∧
      Measure.pi (fun _ : Fin {n} ↦ μ) E ≤ ENNReal.ofReal {lit(delta)} ∧
      ∀ x ∉ E, (List.ofFn (fun j ↦ brier {selected} (x j))).Perm (losses {scale} bins) →
        (∫ z, brier {selected} z ∂μ) ≤ {lit(cap)} := by
  obtain ⟨E, hm, hp, hg⟩ := fixed_event (n := {n}) (by decide) μ (δ := {lit(delta)}) (by norm_num)
  exact ⟨E, hm, hp, fun x hx h ↦ hg x hx {selected} _ _ _ h fixedNumeric⟩
"""


def check_lean(source: Path) -> None:
    proc = subprocess.run(["lake", "env", "lean", str(source.resolve())], cwd=ROOT,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(f"Lean rejected the certificate:\n{proc.stdout.strip()}")


def run(args: argparse.Namespace) -> int:
    try:
        weights = tuple(map(rational, args.weights)) if args.weights is not None else None
        spec = Protocol(args.outcome, tuple(args.models), rational(args.delta), args.scale,
                        args.fixed_horizon, weights, args.optimize_weights)
        issuing = args.command == "iid-risk"
        target = args.out if issuing else args.receipt
        if issuing and target.exists():
            raise ValueError(f"output already exists: {target}")
        report, proof = analyze(args.csv.read_bytes(), spec)
        report["proof_sha256"] = sha256_bytes(proof.encode())
        artifacts = {"CheckRisk.lean": proof.encode(), "certificate.json": canonical_json_bytes(report)}
        if not issuing:
            for name, content in artifacts.items():
                if (target / name).read_bytes() != content:
                    raise ValueError(f"replay differs from {name}")
        if issuing:
            target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=target.parent if issuing else None) as tmp:
            bundle = Path(tmp) / "receipt"
            bundle.mkdir()
            for name, content in artifacts.items():
                (bundle / name).write_bytes(content)
            check_lean(bundle / "CheckRisk.lean")
            if issuing:
                if target.exists():
                    raise ValueError(f"output already exists: {target}")
                bundle.rename(target)
        if report["profile"] == ENSEMBLE_PROFILE:
            for model, weight in zip(spec.models, report["protocol"]["weights"]):
                score = Fraction(report["model_mean_brier"][model])
                bound = Fraction(report["model_anytime_upper"][model])
                print(f"{model}  weight {weight}  observed Brier {float(score):.6f}  "
                      f"anytime upper {float(bound):.6f}")
            print(f"Blended forecast  observed Brier {float(Fraction(report['mean_brier'])):.6f}")
        label = report.get("selected_model", "the weighted ensemble")
        print(f"Lean checked {label} on {report['rows']} rows. "
              f"Anytime Brier upper bound {float(Fraction(report['anytime_upper'])):.6f}.")
        if "fixed_hoeffding_upper" in report:
            print(f"Fixed-horizon Hoeffding upper bound "
                  f"{float(Fraction(report['fixed_hoeffding_upper'])):.6f}.")
        return 0
    except (ValueError, OSError, csv.Error, ZeroDivisionError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1


def register(commands) -> None:
    for name, help_text in (("iid-risk", "certify expected Brier risk from iid prediction rows"),
                            ("verify-iid-risk", "recreate and check an iid risk receipt")):
        parser = commands.add_parser(name, help=help_text)
        parser.add_argument("csv", type=Path)
        parser.add_argument("--outcome", default="outcome")
        parser.add_argument("--models", nargs="+", required=True, help="prespecified forecast columns")
        group = parser.add_mutually_exclusive_group()
        group.add_argument("--weights", nargs="+", help="decimal or rational weights in model order, summing to one")
        group.add_argument("--optimize-weights", action="store_true",
                           help="minimize the anytime upper bound over blends of two models")
        parser.add_argument("--scale", type=int, help="read forecasts as integer numerators over SCALE")
        parser.add_argument("--delta", default="1/20", help="failure probability (default 1/20)")
        parser.add_argument("--fixed-horizon", type=int, help="prespecified row count for Hoeffding comparison")
        parser.add_argument("--out" if name == "iid-risk" else "--receipt", required=True, type=Path)
        parser.set_defaults(handler=run)
