#!/usr/bin/env python3
"""Replay of the all-sample-size empirical-Bernstein PAC-Bayes bound for a
general observation law.

The bound is a transcription of
``FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch.``
``exists_generalInfiniteEmpiricalBernstein_event``:

    R < Rhat_n + (5/2) sqrt(Vhat_n * L_n / n) + 5 L_n / n,
    L_n = KL(posterior || prior) + log(r (r + 1)^2 / delta),  r = floor(log2 n).

Three iid scenarios with real-valued observations and squared loss are
replayed.  Each has an exactly known population risk, so the bound can be
compared with the truth at every sample size.

* ``uniform``: observations uniform on [0,1], constant predictors.
* ``slope``: a covariate and a response on the unit square, predictors
  ``theta * x``.
* ``occupancy_resampled``: rows drawn with replacement from the tracked UCI
  occupancy prediction file, with its two forecasting models as hypotheses
  and the Brier loss.

On every stream the bound is evaluated at every sample size from 2 to the
horizon, for three posteriors chosen after looking at the data.  The output
is numerical evidence about one transcription of the theorem.  It is not a
Lean proof check, it covers a finite horizon and three posterior rules, and
a count of zero violations does not verify the stated probability.

The script uses only the Python standard library.
"""

from __future__ import annotations

import argparse
import csv
import math
import random
import statistics
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Iterable, Sequence

REPO_ROOT = Path(__file__).resolve().parents[1]
DEFAULT_OUT_DIR = REPO_ROOT / "benchmark" / "output"
OCCUPANCY_CSV = (
    REPO_ROOT
    / "applications"
    / "brier_monitor"
    / "generated"
    / "uci357-monitor-predictions-v1.csv"
)
OCCUPANCY_ROWS = 8224
OCCUPANCY_SCALE = 65535
OCCUPANCY_MODELS = ("constant_train_prevalence", "logistic_all_sensor")

SLOPE_SIGNAL = 0.5
SLOPE_NOISE = 0.4

DEFAULT_REPLICATES = 200
DEFAULT_HORIZON = 4096
DEFAULT_DELTA = 0.05
DEFAULT_SEED = 20261202
DEFAULT_GRID_POINTS = 11
POSTERIOR_RULES = ("prior", "erm", "gibbs")
WILSON_Z = 1.959963984540054


# --------------------------------------------------------------------------
# The bound


def nat_log2(n: int) -> int:
    """Return ``floor(log2 n)``, the value of ``Nat.log 2 n``."""
    if n <= 0:
        raise ValueError("n must be positive")
    return n.bit_length() - 1


def complexity(n: int, delta: float, kl: float) -> float:
    """``continuousInfiniteEmpiricalBernsteinComplexity`` for ``n >= 2``."""
    if n < 2:
        raise ValueError("the bound is stated for n >= 2")
    if not 0.0 < delta < 1.0:
        raise ValueError("delta must lie strictly between 0 and 1")
    if kl < 0.0:
        raise ValueError("the Kullback-Leibler term is nonnegative")
    r = nat_log2(n)
    return kl + math.log(r * (r + 1) ** 2 / delta)


def bound(n: int, rhat: float, vhat: float, kl: float, delta: float) -> float:
    """Right-hand side of the theorem at sample size ``n``."""
    term = complexity(n, delta, kl)
    return rhat + 2.5 * math.sqrt(vhat * term / n) + 5.0 * term / n


def kl_divergence(posterior: Sequence[float], prior: Sequence[float]) -> float:
    """Kullback-Leibler divergence of two finitely supported laws."""
    if len(posterior) != len(prior):
        raise ValueError("posterior and prior must have the same length")
    total = 0.0
    for rho, pi in zip(posterior, prior):
        if rho == 0.0:
            continue
        if pi <= 0.0:
            raise ValueError("the posterior must be dominated by the prior")
        total += rho * math.log(rho / pi)
    return max(total, 0.0)


def bessel_variance(total: float, total_sq: float, n: int) -> float:
    """Bessel sample variance from the sum and the sum of squares."""
    if n < 2:
        raise ValueError("the Bessel variance needs n >= 2")
    return max((total_sq - total * total / n) / (n - 1), 0.0)


def wilson_interval(
    successes: int, trials: int, z: float = WILSON_Z
) -> tuple[float, float]:
    """Wilson score interval for a binomial proportion."""
    if trials <= 0:
        raise ValueError("trials must be positive")
    phat = successes / trials
    denom = 1.0 + z * z / trials
    centre = (phat + z * z / (2.0 * trials)) / denom
    half = (
        z
        * math.sqrt(phat * (1.0 - phat) / trials + z * z / (4.0 * trials**2))
        / denom
    )
    low = 0.0 if successes == 0 else max(centre - half, 0.0)
    high = 1.0 if successes == trials else min(centre + half, 1.0)
    return low, high


# --------------------------------------------------------------------------
# Scenarios


@dataclass(frozen=True)
class Scenario:
    """An iid observation law, a finite hypothesis grid and a bounded loss."""

    name: str
    description: str
    hypotheses: list[str]
    prior: list[float]
    population_risk: list[float]
    draw: Callable[[random.Random], Any]
    losses: Callable[[Any], list[float]]


def _grid(grid_points: int) -> list[float]:
    if grid_points < 2:
        raise ValueError("the hypothesis grid needs at least two points")
    return [k / (grid_points - 1) for k in range(grid_points)]


def _labels(grid: Sequence[float]) -> list[str]:
    return [str(round(theta, 6)) for theta in grid]


def uniform_scenario(grid_points: int = DEFAULT_GRID_POINTS) -> Scenario:
    """Uniform observations on [0,1] and constant predictors.

    The loss is ``(theta - z)^2`` and the population risk is
    ``theta^2 - theta + 1/3``.  This is the instance
    ``uniform_squaredLoss_allSampleSizes`` with a uniform prior on a grid.
    """
    grid = _grid(grid_points)

    def draw(rng: random.Random) -> float:
        return rng.random()

    def losses(z: float) -> list[float]:
        return [(theta - z) ** 2 for theta in grid]

    return Scenario(
        name="uniform",
        description=(
            "z uniform on [0,1]; predictor theta on a grid of "
            f"{grid_points} points in [0,1]; loss (theta - z)^2"
        ),
        hypotheses=_labels(grid),
        prior=[1.0 / grid_points] * grid_points,
        population_risk=[theta * theta - theta + 1.0 / 3.0 for theta in grid],
        draw=draw,
        losses=losses,
    )


def slope_scenario(grid_points: int = DEFAULT_GRID_POINTS) -> Scenario:
    """Regression with a covariate on the unit square.

    ``x`` and ``u`` are independent and uniform on [0,1] and
    ``y = SLOPE_SIGNAL * x + SLOPE_NOISE * u``.  The predictor with slope
    ``theta`` has loss ``(theta * x - y)^2``.  This is an instance of
    ``slope_regression_allSampleSizes``.
    """
    grid = _grid(grid_points)
    a, b = SLOPE_SIGNAL, SLOPE_NOISE
    if not (0.0 <= a and 0.0 <= b and a + b <= 1.0):
        raise ValueError("the response must stay in [0,1]")
    second_moment_x = 1.0 / 3.0
    cross_moment = a / 3.0 + b / 4.0
    second_moment_y = a * a / 3.0 + a * b / 2.0 + b * b / 3.0

    def draw(rng: random.Random) -> tuple[float, float]:
        x = rng.random()
        u = rng.random()
        return x, a * x + b * u

    def losses(obs: tuple[float, float]) -> list[float]:
        x, y = obs
        return [(theta * x - y) ** 2 for theta in grid]

    return Scenario(
        name="slope",
        description=(
            "x, u independent uniform on [0,1]; y = "
            f"{a} x + {b} u; slope theta on a grid of {grid_points} points "
            "in [0,1]; loss (theta x - y)^2"
        ),
        hypotheses=_labels(grid),
        prior=[1.0 / grid_points] * grid_points,
        population_risk=[
            theta * theta * second_moment_x
            - 2.0 * theta * cross_moment
            + second_moment_y
            for theta in grid
        ],
        draw=draw,
        losses=losses,
    )


def _occupancy_table() -> list[tuple[int, tuple[int, int]]]:
    rows: list[tuple[int, tuple[int, int]]] = []
    with OCCUPANCY_CSV.open(newline="", encoding="utf-8") as handle:
        for record in csv.DictReader(handle):
            outcome = int(record["outcome"])
            if outcome not in (0, 1):
                raise ValueError("outcomes must be 0 or 1")
            scaled = tuple(int(record[f"{model}_q"]) for model in OCCUPANCY_MODELS)
            if any(not 0 <= q <= OCCUPANCY_SCALE for q in scaled):
                raise ValueError("a scaled prediction is out of range")
            rows.append((outcome, scaled))
    if len(rows) != OCCUPANCY_ROWS:
        raise ValueError(
            f"expected {OCCUPANCY_ROWS} occupancy rows, found {len(rows)}"
        )
    return rows


def occupancy_population_risk_exact() -> list[Fraction]:
    """Exact mean Brier loss of each model over the tracked rows."""
    rows = _occupancy_table()
    totals = [Fraction(0), Fraction(0)]
    for outcome, scaled in rows:
        for k, q in enumerate(scaled):
            totals[k] += (Fraction(q, OCCUPANCY_SCALE) - outcome) ** 2
    return [total / len(rows) for total in totals]


def occupancy_scenario() -> Scenario:
    """Rows drawn with replacement from the tracked occupancy predictions.

    The observation law is the empirical law of the 8,224 tracked rows, so
    the draws are iid by construction and the population risk of each model
    is its mean Brier loss over those rows.  The chronological stream itself
    is not modelled as iid here.
    """
    rows = _occupancy_table()
    table = [
        [(q / OCCUPANCY_SCALE - outcome) ** 2 for q in scaled]
        for outcome, scaled in rows
    ]
    count = len(table)

    def draw(rng: random.Random) -> int:
        return rng.randrange(count)

    def losses(index: int) -> list[float]:
        return table[index]

    return Scenario(
        name="occupancy_resampled",
        description=(
            f"rows drawn with replacement from the {count} tracked UCI "
            "occupancy predictions; hypotheses are the two forecasting "
            "models; Brier loss (q - outcome)^2"
        ),
        hypotheses=list(OCCUPANCY_MODELS),
        prior=[0.5, 0.5],
        population_risk=[
            math.fsum(row[k] for row in table) / count for k in range(2)
        ],
        draw=draw,
        losses=losses,
    )


def default_scenarios(grid_points: int = DEFAULT_GRID_POINTS) -> list[Scenario]:
    return [
        uniform_scenario(grid_points),
        slope_scenario(grid_points),
        occupancy_scenario(),
    ]


# --------------------------------------------------------------------------
# Posteriors chosen after looking at the data


def posterior(
    rule: str, n: int, prior: Sequence[float], rhat: Sequence[float]
) -> list[float]:
    """A posterior on the hypothesis grid, dominated by the prior.

    * ``prior``: the prior itself.
    * ``erm``: a point mass on the hypothesis with the smallest empirical
      risk among those of positive prior mass.
    * ``gibbs``: weights proportional to ``prior * exp(-sqrt(n) * rhat)``.
    """
    support = [k for k, pi in enumerate(prior) if pi > 0.0]
    if not support:
        raise ValueError("the prior has no mass")
    if rule == "prior":
        return list(prior)
    best = min(support, key=lambda k: (rhat[k], k))
    if rule == "erm":
        return [1.0 if k == best else 0.0 for k in range(len(prior))]
    if rule == "gibbs":
        scale = math.sqrt(n)
        weights = [
            pi * math.exp(-scale * (rhat[k] - rhat[best])) if pi > 0.0 else 0.0
            for k, pi in enumerate(prior)
        ]
        total = math.fsum(weights)
        return [w / total for w in weights]
    raise ValueError(f"unknown posterior rule: {rule}")


# --------------------------------------------------------------------------
# Replay


@dataclass(frozen=True)
class Point:
    """The bound and the truth for one posterior at one sample size."""

    empirical_risk: float
    variance: float
    kl: float
    complexity: float
    bound: float
    population_risk: float
    slack: float


@dataclass(frozen=True)
class StreamResult:
    """One stream: recorded points and the smallest slack over all n."""

    points: dict[tuple[str, int], Point]
    min_slack: dict[str, float]
    argmin_slack: dict[str, int]


def replay_stream(
    scenario: Scenario,
    horizon: int,
    delta: float,
    seed: int | str,
    report_sizes: Iterable[int] = (),
    keep: bool = False,
) -> StreamResult:
    """Replay one iid stream and evaluate the bound at every ``n >= 2``.

    Points are recorded at ``report_sizes``, or at every ``n`` when ``keep``
    is set.  The smallest slack is tracked over every ``n`` in both cases.
    """
    if horizon < 2:
        raise ValueError("the horizon must be at least 2")
    rng = random.Random(seed)
    count = len(scenario.hypotheses)
    prior = scenario.prior
    truth = scenario.population_risk
    wanted = set(report_sizes)
    totals = [0.0] * count
    totals_sq = [0.0] * count
    points: dict[tuple[str, int], Point] = {}
    min_slack = {rule: math.inf for rule in POSTERIOR_RULES}
    argmin_slack = {rule: 0 for rule in POSTERIOR_RULES}
    for n in range(1, horizon + 1):
        row = scenario.losses(scenario.draw(rng))
        for k in range(count):
            value = row[k]
            totals[k] += value
            totals_sq[k] += value * value
        if n < 2:
            continue
        rhat = [totals[k] / n for k in range(count)]
        vhat = [bessel_variance(totals[k], totals_sq[k], n) for k in range(count)]
        record = keep or n in wanted
        for rule in POSTERIOR_RULES:
            rho = posterior(rule, n, prior, rhat)
            kl = 0.0 if rule == "prior" else kl_divergence(rho, prior)
            emp = math.fsum(p * r for p, r in zip(rho, rhat))
            var = math.fsum(p * v for p, v in zip(rho, vhat))
            pop = math.fsum(p * r for p, r in zip(rho, truth))
            value = bound(n, emp, var, kl, delta)
            slack = value - pop
            if slack < min_slack[rule]:
                min_slack[rule] = slack
                argmin_slack[rule] = n
            if record:
                points[(rule, n)] = Point(
                    empirical_risk=emp,
                    variance=var,
                    kl=kl,
                    complexity=complexity(n, delta, kl),
                    bound=value,
                    population_risk=pop,
                    slack=slack,
                )
    return StreamResult(points=points, min_slack=min_slack, argmin_slack=argmin_slack)


@dataclass(frozen=True)
class SummaryRow:
    scenario: str
    rule: str
    n: int
    streams: int
    median_empirical_risk: float
    median_variance: float
    median_kl: float
    median_complexity: float
    median_bound: float
    median_population_risk: float
    median_slack: float
    min_slack: float
    fraction_bound_below_one: float


@dataclass(frozen=True)
class ViolationSummary:
    scenario: str
    rule: str
    streams: int
    horizon: int
    streams_with_violation: int
    wilson_upper: float
    min_slack: float
    min_slack_sample_size: int


@dataclass(frozen=True)
class ExperimentResult:
    replicates: int
    horizon: int
    delta: float
    seed: int
    grid_points: int
    report_sizes: tuple[int, ...]
    scenario_descriptions: tuple[tuple[str, str], ...]
    rows: tuple[SummaryRow, ...]
    violations: tuple[ViolationSummary, ...]


def default_report_sizes(horizon: int) -> tuple[int, ...]:
    """Powers of four from 16 up to the horizon, and the horizon itself."""
    sizes = []
    n = 16
    while n <= horizon:
        sizes.append(n)
        n *= 4
    if horizon not in sizes:
        sizes.append(horizon)
    return tuple(sorted(sizes))


def run_experiment(
    replicates: int = DEFAULT_REPLICATES,
    horizon: int = DEFAULT_HORIZON,
    delta: float = DEFAULT_DELTA,
    seed: int = DEFAULT_SEED,
    grid_points: int = DEFAULT_GRID_POINTS,
    report_sizes: Sequence[int] | None = None,
) -> ExperimentResult:
    """Replay ``replicates`` independent streams of every scenario."""
    if replicates <= 0:
        raise ValueError("replicates must be positive")
    sizes = tuple(report_sizes) if report_sizes else default_report_sizes(horizon)
    if any(n < 2 or n > horizon for n in sizes):
        raise ValueError("report sizes must lie between 2 and the horizon")
    rows: list[SummaryRow] = []
    violations: list[ViolationSummary] = []
    scenarios = default_scenarios(grid_points)
    for scenario in scenarios:
        results = [
            replay_stream(
                scenario,
                horizon,
                delta,
                seed=f"{seed}:{scenario.name}:{replicate}",
                report_sizes=sizes,
            )
            for replicate in range(replicates)
        ]
        for rule in POSTERIOR_RULES:
            for n in sizes:
                pts = [result.points[(rule, n)] for result in results]
                rows.append(
                    SummaryRow(
                        scenario=scenario.name,
                        rule=rule,
                        n=n,
                        streams=replicates,
                        median_empirical_risk=statistics.median(
                            p.empirical_risk for p in pts
                        ),
                        median_variance=statistics.median(p.variance for p in pts),
                        median_kl=statistics.median(p.kl for p in pts),
                        median_complexity=statistics.median(
                            p.complexity for p in pts
                        ),
                        median_bound=statistics.median(p.bound for p in pts),
                        median_population_risk=statistics.median(
                            p.population_risk for p in pts
                        ),
                        median_slack=statistics.median(p.slack for p in pts),
                        min_slack=min(p.slack for p in pts),
                        fraction_bound_below_one=sum(p.bound < 1.0 for p in pts)
                        / replicates,
                    )
                )
            worst = min(results, key=lambda result: result.min_slack[rule])
            violated = sum(result.min_slack[rule] <= 0.0 for result in results)
            violations.append(
                ViolationSummary(
                    scenario=scenario.name,
                    rule=rule,
                    streams=replicates,
                    horizon=horizon,
                    streams_with_violation=violated,
                    wilson_upper=wilson_interval(violated, replicates)[1],
                    min_slack=worst.min_slack[rule],
                    min_slack_sample_size=worst.argmin_slack[rule],
                )
            )
    return ExperimentResult(
        replicates=replicates,
        horizon=horizon,
        delta=delta,
        seed=seed,
        grid_points=grid_points,
        report_sizes=sizes,
        scenario_descriptions=tuple((s.name, s.description) for s in scenarios),
        rows=tuple(rows),
        violations=tuple(violations),
    )


# --------------------------------------------------------------------------
# Output


CSV_FIELDS = (
    "scenario",
    "rule",
    "n",
    "streams",
    "median_empirical_risk",
    "median_variance",
    "median_kl",
    "median_complexity",
    "median_bound",
    "median_population_risk",
    "median_slack",
    "min_slack",
    "fraction_bound_below_one",
)


def _fmt(value: float) -> str:
    return f"{value:.6f}"


def _text_table(
    headers: Sequence[str], rows: Sequence[Sequence[str]], left: int
) -> list[str]:
    """A fenced fixed-width table; the first ``left`` columns are left-aligned."""
    widths = [
        max(len(headers[k]), *(len(row[k]) for row in rows))
        for k in range(len(headers))
    ]

    def line(cells: Sequence[str]) -> str:
        parts = [
            cell.ljust(widths[k]) if k < left else cell.rjust(widths[k])
            for k, cell in enumerate(cells)
        ]
        return "  ".join(parts).rstrip()

    return ["```text", line(headers), *(line(row) for row in rows), "```"]


def render_markdown(result: ExperimentResult) -> str:
    lines = [
        "# General-observation empirical-Bernstein replay",
        "",
        "Generated by `python3 benchmark/general_observation_empirical_bernstein.py`.",
        "The values are floating-point evidence about one transcription of",
        "`exists_generalInfiniteEmpiricalBernstein_event`, not a Lean proof",
        "check.",
        "",
        "## Formula",
        "",
        "Let `r = floor(log2 n)` and `L_n = KL + log(r(r+1)^2/delta)`.",
        "For every `n >= 2` the bound is",
        "`Rhat_n + (5/2)sqrt(Vhat_n L_n/n) + 5 L_n/n`.",
        "`Rhat_n` is the posterior average of the mean of the first `n`",
        "losses, and `Vhat_n` is the posterior average of the Bessel variance",
        "of each hypothesis's first `n` losses.",
        "",
        "## Setup",
        "",
        f"- `delta = {result.delta}`, horizon `N = {result.horizon}`,",
        f"  `{result.replicates}` independent streams per scenario, seed",
        f"  `{result.seed}`.",
        "- The bound is evaluated at every `n` from `2` to `N` on every stream.",
        "- Posteriors are chosen after looking at the first `n` observations:",
        "  `prior` (the prior itself), `erm` (a point mass on the empirical",
        "  risk minimizer) and `gibbs` (weights proportional to",
        "  `prior * exp(-sqrt(n) * Rhat)`).",
        "- Each scenario has an exactly known population risk.",
        "",
        "Scenarios:",
        "",
    ]
    for name, description in result.scenario_descriptions:
        lines.append(f"- `{name}`: {description}.")
    lines += [
        "",
        "In `occupancy_resampled` the observation law is the empirical law of",
        "the tracked rows, so the draws are iid by construction. The",
        "chronological occupancy stream itself is not modelled as iid here.",
        "",
        "## Bound against the truth",
        "",
        "Medians over streams. `R` is the population risk of the chosen",
        "posterior and `slack` is the bound minus `R`. `min slack` is the",
        "smallest slack over streams at that `n`, and `below 1` is the fraction",
        "of streams whose bound is below `1`, the nonvacuous range for a loss",
        "in `[0,1]`.",
        "",
    ]
    lines += _text_table(
        (
            "scenario",
            "posterior",
            "n",
            "Rhat",
            "Vhat",
            "KL",
            "L_n",
            "bound",
            "R",
            "slack",
            "min slack",
            "below 1",
        ),
        [
            (
                row.scenario,
                row.rule,
                str(row.n),
                _fmt(row.median_empirical_risk),
                _fmt(row.median_variance),
                _fmt(row.median_kl),
                _fmt(row.median_complexity),
                _fmt(row.median_bound),
                _fmt(row.median_population_risk),
                _fmt(row.median_slack),
                _fmt(row.min_slack),
                f"{row.fraction_bound_below_one:.3f}",
            )
            for row in result.rows
        ],
        left=2,
    )
    lines.append("")
    lines += [
        "## Streams on which the bound failed",
        "",
        "A stream counts as a failure if the population risk of the chosen",
        "posterior reaches the bound at any `n` from `2` to `N`. The last two",
        "columns give the smallest slack over all streams and sample sizes and",
        "the sample size at which it occurred.",
        "",
    ]
    lines += _text_table(
        (
            "scenario",
            "posterior",
            "streams",
            "failures",
            "Wilson 95% upper",
            "smallest slack",
            "at n",
        ),
        [
            (
                item.scenario,
                item.rule,
                str(item.streams),
                str(item.streams_with_violation),
                _fmt(item.wilson_upper),
                _fmt(item.min_slack),
                str(item.min_slack_sample_size),
            )
            for item in result.violations
        ],
        left=2,
    )
    lines += [
        "",
        "## Reading the numbers",
        "",
        "- The theorem bounds by `delta` the probability that some `n >= 2`",
        "  and some admissible posterior violate the bound on an infinite iid",
        "  path. This replay looks at a finite horizon and three posterior",
        "  rules, so a failure count of zero is consistent with the theorem and",
        "  does not verify the stated probability.",
        "- The observation laws of `uniform` and `slope` have no atoms.",
        "  `occupancy_resampled` uses real predictions with a finitely",
        "  supported law.",
        "- Losses lie in `[0,1]` and the hypothesis grids are finite. The",
        "  theorem itself allows any prior on any measurable hypothesis space.",
        "",
    ]
    return "\n".join(lines)


def write_outputs(result: ExperimentResult, out_dir: Path) -> tuple[Path, Path]:
    out_dir.mkdir(parents=True, exist_ok=True)
    csv_path = out_dir / "general_observation_empirical_bernstein.csv"
    md_path = out_dir / "general_observation_empirical_bernstein.md"
    with csv_path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.writer(handle, lineterminator="\n")
        writer.writerow(CSV_FIELDS)
        for row in result.rows:
            writer.writerow([getattr(row, field) for field in CSV_FIELDS])
    md_path.write_text(render_markdown(result), encoding="utf-8")
    return csv_path, md_path


CHECK_RELATIVE_TOLERANCE = 1e-9
CHECK_ABSOLUTE_TOLERANCE = 1e-12


def compare_with_tracked(result: ExperimentResult, csv_path: Path) -> list[str]:
    """Differences between a fresh run and a tracked CSV file.

    Text and integer columns must agree exactly.  Floating-point columns are
    compared with a small tolerance, because the last digits of ``exp`` and
    ``log`` may differ between platforms.
    """
    if not csv_path.is_file():
        return [f"missing tracked file: {csv_path}"]
    with csv_path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        if tuple(reader.fieldnames or ()) != CSV_FIELDS:
            return ["the tracked header differs from the expected columns"]
        tracked = list(reader)
    if len(tracked) != len(result.rows):
        return [
            f"row count differs: tracked {len(tracked)}, fresh {len(result.rows)}"
        ]
    problems: list[str] = []
    for index, (old_row, new_row) in enumerate(zip(tracked, result.rows), start=2):
        for field in CSV_FIELDS:
            fresh = getattr(new_row, field)
            stored = old_row[field]
            if isinstance(fresh, float):
                same = math.isclose(
                    float(stored),
                    fresh,
                    rel_tol=CHECK_RELATIVE_TOLERANCE,
                    abs_tol=CHECK_ABSOLUTE_TOLERANCE,
                )
            else:
                same = stored == str(fresh)
            if not same:
                problems.append(
                    f"line {index}, {field}: tracked {stored}, fresh {fresh}"
                )
    return problems


# --------------------------------------------------------------------------
# Self-test and command line


def self_test() -> None:
    assert [nat_log2(n) for n in (1, 2, 3, 4, 1023, 1024)] == [0, 1, 1, 2, 9, 10]
    assert math.isclose(complexity(1024, 0.05, 0.0), math.log(24200.0))
    assert math.isclose(
        bound(1024, 0.1, 0.01, 0.0, 0.05),
        0.1
        + 2.5 * math.sqrt(0.01 * math.log(24200.0) / 1024)
        + 5.0 * math.log(24200.0) / 1024,
    )
    assert kl_divergence([0.0, 1.0], [0.5, 0.5]) == math.log(2.0)
    assert math.isclose(bessel_variance(3.0, 5.0, 2), 0.5)
    low, high = wilson_interval(0, 200)
    assert low == 0.0 and 0.0 < high < 0.02
    uniform = uniform_scenario(11)
    assert math.isclose(uniform.population_risk[5], 1.0 / 12.0)
    slope = slope_scenario(11)
    assert all(0.0 <= risk <= 1.0 for risk in slope.population_risk)
    occupancy = occupancy_scenario()
    exact = occupancy_population_risk_exact()
    assert all(
        math.isclose(float(e), r, rel_tol=1e-12)
        for e, r in zip(exact, occupancy.population_risk)
    )
    result = run_experiment(replicates=4, horizon=64, delta=0.05, seed=1)
    assert result == run_experiment(replicates=4, horizon=64, delta=0.05, seed=1)
    assert all(item.streams_with_violation == 0 for item in result.violations)


def main(argv: Iterable[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay the all-sample-size empirical-Bernstein PAC-Bayes "
        "bound for a general observation law."
    )
    parser.add_argument("--replicates", type=int, default=DEFAULT_REPLICATES)
    parser.add_argument("--horizon", type=int, default=DEFAULT_HORIZON)
    parser.add_argument("--delta", type=float, default=DEFAULT_DELTA)
    parser.add_argument("--seed", type=int, default=DEFAULT_SEED)
    parser.add_argument("--grid-points", type=int, default=DEFAULT_GRID_POINTS)
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_OUT_DIR)
    parser.add_argument(
        "--quick",
        action="store_true",
        help="20 streams and horizon 256; prints a summary and writes nothing",
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="rerun and compare with the tracked CSV file; writes nothing",
    )
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args(list(argv) if argv is not None else None)
    if args.check and args.quick:
        parser.error("--check and --quick cannot be combined")

    if args.self_test:
        self_test()
        print("general-observation empirical-Bernstein replay self-test passed")
        return 0

    if args.quick:
        result = run_experiment(
            replicates=20,
            horizon=256,
            delta=args.delta,
            seed=args.seed,
            grid_points=args.grid_points,
        )
    else:
        result = run_experiment(
            replicates=args.replicates,
            horizon=args.horizon,
            delta=args.delta,
            seed=args.seed,
            grid_points=args.grid_points,
        )

    for item in result.violations:
        print(
            f"{item.scenario:20s} {item.rule:6s} failures "
            f"{item.streams_with_violation}/{item.streams} "
            f"smallest slack {item.min_slack:.6f} at n={item.min_slack_sample_size}"
        )
    if args.check:
        csv_path = args.out_dir / "general_observation_empirical_bernstein.csv"
        md_path = args.out_dir / "general_observation_empirical_bernstein.md"
        problems = compare_with_tracked(result, csv_path)
        if not md_path.is_file():
            problems.append(f"missing tracked file: {md_path}")
        for problem in problems[:20]:
            print(problem)
        if problems:
            print(f"tracked output differs from a fresh run ({len(problems)})")
            return 1
        print("tracked output matches a fresh run")
        return 0
    if not args.quick:
        csv_path, md_path = write_outputs(result, args.out_dir)
        print(f"wrote {csv_path}")
        print(f"wrote {md_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
