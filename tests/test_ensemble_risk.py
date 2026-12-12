"""Numerical, kernel and end-to-end checks of the ensemble receipt."""

import json
import subprocess
import sys
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from benchmark import spambase_ensemble as spam

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import formalslt_iid_risk as risk
from formalslt import main
from formalslt_ensemble import best_blend

HALF = Fraction(1, 2)
SPEC = risk.Protocol("y", ("a", "b"), Fraction(1, 20), None, None, (HALF, HALF))


@pytest.mark.parametrize("value", ["1e-513", "1e-٥١٣", "0." + "0" * 512])
def test_precision_guard(value):
    with pytest.raises(ValueError, match="precision"):
        risk.rational(value)


def test_pairing_preserves_disagreement():
    # Identical marginal error histograms, different joint errors.
    together, _ = risk.analyze(b"y,a,b\n0,1,1\n0,0,0\n", SPEC)
    apart, _ = risk.analyze(b"y,a,b\n0,1,0\n0,0,1\n", SPEC)
    assert together["model_mean_brier"] == apart["model_mean_brier"] == {"a": "1/2", "b": "1/2"}
    assert together["mean_brier"] == "1/2"
    assert apart["mean_brier"] == "1/4"
    assert Fraction(apart["anytime_upper"]) < Fraction(together["anytime_upper"])


@pytest.mark.parametrize("weights", [(HALF,), (HALF, HALF, HALF), (-1, 2), (0, 0), (1, HALF)])
def test_reject_invalid_weights(weights):
    with pytest.raises(ValueError, match="weight"):
        replace(SPEC, weights=weights)


def test_optimization_requires_two_models_and_no_manual_weights():
    with pytest.raises(ValueError, match="exactly two"):
        replace(SPEC, optimize=True)
    with pytest.raises(ValueError, match="exactly two"):
        replace(SPEC, optimize=True, weights=None, models=("a", "b", "c"))


def test_optimum_at_boundaries_interior_and_tie():
    for a, cross, b, expected in [(1, 2, 3, 1), (4, 6, 1, 0), (1, 1, 1, 1),
                                  (1, 0, 3, Fraction(3, 4)), (2, 3, 5, 1), (5, 3, 2, 0)]:
        x, y = best_blend(Fraction(a), Fraction(cross), Fraction(b))
        assert (x, y) == (expected, 1 - expected)


def test_zero_weight_and_three_models(tmp_path):
    csv = tmp_path / "predictions.csv"
    csv.write_text("y,a,b,c\n0,0,1/3,0.5\n1,0,0,0.75\n0,1,0,1\n")
    out = tmp_path / "receipt"
    args = [str(csv), "--outcome", "y", "--models", "a", "b", "c", "--weights", "0", "0.3", "7/10"]
    assert main(["iid-risk", *args, "--out", str(out)]) == 0
    result = json.loads((out / "certificate.json").read_text())
    losses = [Fraction(9, 20) ** 2, Fraction(19, 40) ** 2, Fraction(7, 10) ** 2]
    assert Fraction(result["mean_brier"]) == sum(losses) / 3
    assert "fixed_hoeffding_upper" not in result
    assert result["protocol"]["weights"] == ["0", "3/10", "7/10"]
    assert main(["verify-iid-risk", *args[:-3], "1", "0", "0", "--receipt", str(out)]) == 1


def test_endpoint_and_optimality_are_both_checked(tmp_path):
    spec = replace(SPEC, weights=None, optimize=True)
    result, proof = risk.analyze(b"y,a,b\n0,0,1\n1,1,0\n", spec)
    assert result["protocol"]["weights"] == ["1", "0"]
    source = tmp_path / "CheckRisk.lean"
    source.write_text(proof)
    risk.check_lean(source)
    # Swapping the objective's sides makes a false claim for the competitor (0, 1).
    claim = "combine weights upper ≤ combine v upper"
    assert claim in proof
    source.write_text(proof.replace(claim, "combine v upper ≤ combine weights upper"))
    with pytest.raises(ValueError, match="Lean rejected"):
        risk.check_lean(source)
    cap = risk.lit(Fraction(result["anytime_upper"]))
    assert cap in proof
    source.write_text(proof.replace(cap, "(0 : ℝ)"))
    with pytest.raises(ValueError, match="Lean rejected"):
        risk.check_lean(source)


def test_offline_spambase_replay_and_optimized_certificate(tmp_path):
    equal = tmp_path / "equal"
    spam.replay(equal)
    result = json.loads((equal / "certificate.json").read_text())
    assert Fraction(result["mean_brier"]) == Fraction(8137475297, 95920000000)
    assert Fraction(result["anytime_upper"]) == Fraction("0.141606")
    assert Fraction(result["fixed_hoeffding_upper"]) == Fraction("0.117607")
    optimized = tmp_path / "optimized"
    args = [str(spam.PREDICTIONS), "--models", "words", "typography", "--scale", "10000",
            "--fixed-horizon", "2398", "--optimize-weights"]
    assert main(["iid-risk", *args, "--out", str(optimized)]) == 0
    published = ROOT / "applications/brier_monitor/generated/spambase-ensemble-v1"
    for name in ("CheckRisk.lean", "certificate.json"):
        assert (optimized / name).read_bytes() == (published / name).read_bytes()
    assert main(["verify-iid-risk", *args, "--receipt", str(published)]) == 0
    chosen = json.loads((optimized / "certificate.json").read_text())
    assert chosen["protocol"]["weights"] == ["72553/112706", "40153/112706"]
    assert Fraction(chosen["anytime_upper"]) == Fraction("0.139277")
    assert Fraction(chosen["fixed_hoeffding_upper"]) == Fraction("0.115111")
    assert Fraction(chosen["mean_brier"]) < Fraction(result["mean_brier"])
    assert main(["verify-iid-risk", *args[:-1], "--weights", *chosen["protocol"]["weights"],
                 "--receipt", str(optimized)]) == 1


def test_optimized_occupancy(tmp_path):
    out = tmp_path / "occupancy"
    subprocess.run([sys.executable, str(ROOT / "benchmark/occupancy_iid_certificate.py"),
                    "--out", str(out), "--optimize-weights"], check=True)
    result = json.loads((out / "receipt/certificate.json").read_text())
    assert result["protocol"]["weights"] == ["6257/34798", "28541/34798"]
    assert Fraction(result["anytime_upper"]) == Fraction("0.092024")
    assert Fraction(result["fixed_hoeffding_upper"]) == Fraction("0.082598")
