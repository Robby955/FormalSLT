"""Tests for the general-observation empirical-Bernstein replay benchmark."""

from __future__ import annotations

import csv
import importlib.util
import math
import random
import statistics
import sys
from fractions import Fraction
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
SCRIPT = REPO_ROOT / "benchmark" / "general_observation_empirical_bernstein.py"
STITCH = (
    REPO_ROOT
    / "FormalSLT"
    / "PACBayes"
    / "GeneralObservationInfiniteEmpiricalBernsteinStitch.lean"
)
COMPLEXITY = (
    REPO_ROOT
    / "FormalSLT"
    / "PACBayes"
    / "ContinuousInfiniteEmpiricalBernsteinStitch.lean"
)
BESSEL = REPO_ROOT / "FormalSLT" / "Statistics" / "ClassicalEstimation.lean"
ENDPOINT_EXAMPLE = (
    REPO_ROOT / "examples" / "CheckGeneralObservationFiniteHypothesis.lean"
)


def _load():
    spec = importlib.util.spec_from_file_location("go_eb_benchmark", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


bench = _load()


def _flat(text: str) -> str:
    return " ".join(text.split())


def test_nat_log2_matches_floor_log2():
    expected = {1: 0, 2: 1, 3: 1, 4: 2, 7: 2, 8: 3, 1023: 9, 1024: 10, 4096: 12}
    for n, r in expected.items():
        assert bench.nat_log2(n) == r
    with pytest.raises(ValueError):
        bench.nat_log2(0)


def test_complexity_is_kl_plus_logarithmic_term():
    value = bench.complexity(1024, 0.05, math.log(2.0))
    # r = 10, so the logarithm is log(10 * 11^2 / 0.05) = log(24200).
    assert math.isclose(value, math.log(2.0) + math.log(24200.0), rel_tol=1e-12)
    assert abs(value - 10.787255) < 1e-6


def test_bound_uses_the_theorem_constants():
    n, rhat, vhat, kl, delta = 1024, 0.1, 0.01, 0.0, 0.05
    complexity = math.log(24200.0)
    expected = (
        rhat + 2.5 * math.sqrt(vhat * complexity / n) + 5.0 * complexity / n
    )
    value = bench.bound(n, rhat, vhat, kl, delta)
    assert math.isclose(value, expected, rel_tol=1e-12)
    assert abs(expected - 0.174109) < 1e-6
    with pytest.raises(ValueError):
        bench.bound(1, rhat, vhat, kl, delta)
    with pytest.raises(ValueError):
        bench.bound(n, rhat, vhat, kl, 1.0)


def test_transcription_is_bound_to_the_lean_statement():
    """The Python formulas quote the Lean statement they transcribe."""
    stitch = _flat(STITCH.read_text(encoding="utf-8"))
    start = stitch.index("theorem exists_generalInfiniteEmpiricalBernstein_event")
    theorem = stitch[start:]
    assert "∀ x, x ∉ E → ∀ n : ℕ, 2 ≤ n →" in theorem
    assert "(5 / 2 : ℝ) * Real.sqrt" in theorem
    assert (
        "continuousInfiniteEmpiricalBernsteinComplexity n delta prior posterior"
        " / (n : ℝ)) + 5 * continuousInfiniteEmpiricalBernsteinComplexity"
        " n delta prior posterior / (n : ℝ)"
    ) in theorem
    assert "0 < delta) (hdelta_one : delta < 1)" in theorem
    statistics_source = _flat(BESSEL.read_text(encoding="utf-8"))
    assert (
        "def sampleVarianceBessel {n : ℕ} (x : Fin n → ℝ) : ℝ :="
        " (∑ i, (x i - sampleMean x) ^ 2) / ((n : ℝ) - 1)"
    ) in statistics_source
    definition = _flat(COMPLEXITY.read_text(encoding="utf-8"))
    assert (
        "(InformationTheory.klDiv posterior prior).toReal + Real.log"
        " ((((Nat.log 2 n : ℕ) : ℝ) * (((Nat.log 2 n : ℕ) : ℝ) + 1) ^ (2 : Nat))"
        " / delta)"
    ) in definition


def test_kl_divergence():
    uniform = [0.25, 0.25, 0.25, 0.25]
    assert bench.kl_divergence(uniform, uniform) == 0.0
    assert math.isclose(
        bench.kl_divergence([0.0, 1.0, 0.0, 0.0], uniform), math.log(4.0)
    )
    mixed = [0.5, 0.5, 0.0, 0.0]
    assert math.isclose(bench.kl_divergence(mixed, uniform), math.log(2.0))
    with pytest.raises(ValueError):
        bench.kl_divergence([0.5, 0.5], [1.0, 0.0])


def test_bessel_variance_matches_the_standard_library():
    values = [0.1, 0.4, 0.35, 0.8, 0.05]
    total = sum(values)
    total_sq = sum(v * v for v in values)
    assert math.isclose(
        bench.bessel_variance(total, total_sq, len(values)),
        statistics.variance(values),
        rel_tol=1e-12,
    )
    assert bench.bessel_variance(1.5, 0.75, 3) >= 0.0


def test_uniform_scenario_population_risk_is_exact():
    scenario = bench.uniform_scenario(grid_points=11)
    assert len(scenario.hypotheses) == 11
    assert math.isclose(sum(scenario.prior), 1.0)
    # R(theta) = theta^2 - theta + 1/3 for z uniform on [0,1].
    by_theta = dict(zip(scenario.hypotheses, scenario.population_risk))
    assert math.isclose(by_theta["0.5"], 1.0 / 12.0, rel_tol=1e-12)
    assert math.isclose(by_theta["0.0"], 1.0 / 3.0, rel_tol=1e-12)
    assert math.isclose(by_theta["1.0"], 1.0 / 3.0, rel_tol=1e-12)


def test_slope_scenario_population_risk_matches_quadrature():
    scenario = bench.slope_scenario(grid_points=11)
    steps = 400
    for label, risk in zip(scenario.hypotheses, scenario.population_risk):
        theta = float(label)
        total = 0.0
        for i in range(steps):
            x = (i + 0.5) / steps
            for j in range(steps):
                u = (j + 0.5) / steps
                y = bench.SLOPE_SIGNAL * x + bench.SLOPE_NOISE * u
                total += (theta * x - y) ** 2
        assert abs(total / steps**2 - risk) < 1e-5


def test_scenario_losses_stay_in_the_unit_interval():
    rng = random.Random(7)
    for scenario in (
        bench.uniform_scenario(grid_points=11),
        bench.slope_scenario(grid_points=11),
        bench.occupancy_scenario(),
    ):
        for _ in range(200):
            losses = scenario.losses(scenario.draw(rng))
            assert len(losses) == len(scenario.hypotheses)
            assert all(0.0 <= value <= 1.0 for value in losses)


def test_occupancy_scenario_is_bound_to_the_tracked_predictions():
    scenario = bench.occupancy_scenario()
    assert scenario.hypotheses == [
        "constant_train_prevalence",
        "logistic_all_sensor",
    ]
    assert scenario.prior == [0.5, 0.5]
    assert bench.OCCUPANCY_ROWS == 8224
    # The logistic model's mean Brier loss over the tracked rows.
    assert abs(scenario.population_risk[1] - 0.061198) < 1e-6
    exact = bench.occupancy_population_risk_exact()
    assert isinstance(exact[1], Fraction)
    assert math.isclose(float(exact[1]), scenario.population_risk[1], rel_tol=1e-12)
    assert scenario.population_risk[1] < scenario.population_risk[0]


def test_posterior_rules_are_probability_vectors_dominated_by_the_prior():
    prior = [0.25, 0.25, 0.5, 0.0]
    rhat = [0.3, 0.1, 0.2, 0.0]
    for rule in bench.POSTERIOR_RULES:
        posterior = bench.posterior(rule, 64, prior, rhat)
        assert math.isclose(sum(posterior), 1.0, rel_tol=1e-12)
        assert all(p >= 0.0 for p in posterior)
        assert posterior[3] == 0.0
    assert bench.posterior("prior", 64, prior, rhat) == prior
    assert bench.posterior("erm", 64, prior, rhat) == [0.0, 1.0, 0.0, 0.0]


def test_stream_statistics_match_a_direct_recomputation():
    scenario = bench.uniform_scenario(grid_points=5)
    horizon = 40
    trace = bench.replay_stream(scenario, horizon, 0.05, seed="check", keep=True)
    rng = random.Random("check")
    observations = [scenario.draw(rng) for _ in range(horizon)]
    for n in (2, 17, 40):
        losses = [scenario.losses(obs) for obs in observations[:n]]
        prior = scenario.prior
        rhat = [statistics.fmean(row[k] for row in losses) for k in range(5)]
        vhat = [statistics.variance([row[k] for row in losses]) for k in range(5)]
        rho = bench.posterior("gibbs", n, prior, rhat)
        expected = bench.bound(
            n,
            sum(p * r for p, r in zip(rho, rhat)),
            sum(p * v for p, v in zip(rho, vhat)),
            bench.kl_divergence(rho, prior),
            0.05,
        )
        assert math.isclose(trace.points[("gibbs", n)].bound, expected, rel_tol=1e-9)


def test_quick_run_is_deterministic_and_has_no_violation():
    first = bench.run_experiment(replicates=6, horizon=128, delta=0.05, seed=11)
    second = bench.run_experiment(replicates=6, horizon=128, delta=0.05, seed=11)
    assert first == second
    assert {row.scenario for row in first.rows} == {
        "uniform",
        "slope",
        "occupancy_resampled",
    }
    for summary in first.violations:
        assert summary.streams == 6
        assert summary.streams_with_violation == 0
    for row in first.rows:
        assert row.min_slack > 0.0


def test_tracked_output_matches_a_fresh_run():
    """The committed report is the output of the default run."""
    result = bench.run_experiment()
    tracked = bench.DEFAULT_OUT_DIR / "general_observation_empirical_bernstein.csv"
    assert bench.compare_with_tracked(result, tracked) == []
    report = bench.DEFAULT_OUT_DIR / "general_observation_empirical_bernstein.md"
    assert _flat(report.read_text(encoding="utf-8")) == _flat(
        bench.render_markdown(result)
    )
    assert len(result.rows) == 3 * len(bench.POSTERIOR_RULES) * len(
        result.report_sizes
    )
    for summary in result.violations:
        assert summary.streams == bench.DEFAULT_REPLICATES
        assert summary.horizon == bench.DEFAULT_HORIZON
        assert summary.streams_with_violation == 0
        assert summary.min_slack > 0.0


def test_lean_endpoint_covers_the_tracked_occupancy_row():
    """The Lean endpoint example uses thresholds above the tracked medians.

    `twoModel_endpoint_at_4096` assumes an observed mean of at most
    `611/10000` and a Bessel variance of at most `278/10000` for two models at
    `n = 4096` and `delta = 1/20`, and concludes a mean below `97/1000`.
    """
    source = _flat(ENDPOINT_EXAMPLE.read_text(encoding="utf-8"))
    assert "theorem twoModel_endpoint_at_4096" in source
    assert "611 / 10000 →" in source and "278 / 10000 →" in source
    assert "(∫ z, modelScore k z ∂mu) < 97 / 1000" in source
    with (
        bench.DEFAULT_OUT_DIR / "general_observation_empirical_bernstein.csv"
    ).open(newline="", encoding="utf-8") as handle:
        rows = [
            row
            for row in csv.DictReader(handle)
            if (row["scenario"], row["rule"], row["n"])
            == ("occupancy_resampled", "erm", "4096")
        ]
    assert len(rows) == 1
    row = rows[0]
    assert float(row["median_empirical_risk"]) <= 611 / 10000
    assert float(row["median_variance"]) <= 278 / 10000
    assert math.isclose(float(row["median_kl"]), math.log(2.0), rel_tol=1e-12)
    # The endpoint arithmetic, with the complexity ceiling used in Lean.
    ceiling = 611 / 10000 + 2.5 * math.sqrt(278 / 10000 * 11.33 / 4096)
    ceiling += 5 * 11.33 / 4096
    assert bench.complexity(4096, 0.05, math.log(2.0)) <= 11.33
    assert float(row["median_bound"]) <= ceiling < 97 / 1000


def test_compare_with_tracked_reports_a_changed_value(tmp_path):
    result = bench.run_experiment(replicates=3, horizon=32, delta=0.05, seed=5)
    csv_path, _ = bench.write_outputs(result, tmp_path)
    assert bench.compare_with_tracked(result, csv_path) == []
    lines = csv_path.read_text(encoding="utf-8").splitlines()
    cells = lines[1].split(",")
    position = bench.CSV_FIELDS.index("median_bound")
    cells[position] = repr(float(cells[position]) + 1e-3)
    lines[1] = ",".join(cells)
    csv_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    problems = bench.compare_with_tracked(result, csv_path)
    assert len(problems) == 1 and "median_bound" in problems[0]
    assert bench.compare_with_tracked(result, tmp_path / "absent.csv")


def test_self_test_passes():
    bench.self_test()
