"""Adversarial checks at the CSV, receipt, and independent Lean program boundaries."""

import argparse
import hashlib
import json
import random
import subprocess
import sys
from dataclasses import replace
from fractions import Fraction
from pathlib import Path

import pytest

from benchmark import general_observation_empirical_bernstein as occupancy

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import formalslt_iid_risk as issuer
import verify_brier_rows as checker

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT / "applications/brier_monitor/generated"
BASE = issuer.Protocol("y", ("a", "b"), Fraction(1, 20), 1, None)
HALF = (Fraction(1, 2), Fraction(1, 2))
RAW = b"y,a,b\n0,0,0\n0,1,1\n"
DIFFERENT = b"y,a,b\n0,0,1\n1,1,0\n"


@pytest.fixture(scope="module", autouse=True)
def build_checker():
    subprocess.run(["lake", "build", "FormalSLT.Applications.VerifiedBrierChecker",
                    "FormalSLT.Applications.VerifiedBrierFixed",
                    "FormalSLT.Applications.ProductBrier"], cwd=ROOT, check=True)


def report(raw=RAW, spec=BASE):
    cert, proof = issuer.analyze(raw, spec)
    cert["proof_sha256"] = hashlib.sha256(proof.encode()).hexdigest()
    return cert


def run(tmp_path, raw, cert, *options):
    stream = tmp_path / "stream.csv"
    stream.write_bytes(raw)
    (tmp_path / "certificate.json").write_text(json.dumps(cert))
    return checker.main([str(stream), "--receipt", str(tmp_path), "--outcome", "y",
                         "--models", "a", "b", "--scale", "1", *options])


def test_released_selected_occupancy(tmp_path, capsys):
    table = occupancy._occupancy_table()
    rng = random.Random("20261202:occupancy_resampled:0")
    lines = ["outcome,constant_train_prevalence,logistic_all_sensor"]
    for _ in range(4096):
        y, (a, b) = table[rng.randrange(len(table))]
        lines.append(f"{y},{a},{b}")
    stream = tmp_path / "occupancy.csv"
    stream.write_bytes(("\n".join(lines) + "\n").encode("ascii"))
    assert checker.main([str(stream), "--receipt", str(RELEASE / "occupancy-iid-risk-v1"),
                         "--scale", "65535", "--models", *occupancy.OCCUPANCY_MODELS,
                         "--fixed-horizon", "4096", "--expected-sha256",
                         "4c535644fc385a46f46903ffc768af99b8b32eb5c23937f87b26d1b5502b0e0e"]) == 0
    assert "anytime_upper=24033/250000 fixed_upper=16711/200000" in capsys.readouterr().out


def test_released_optimized_spambase(capsys):
    assert checker.main([str(ROOT / "benchmark/output/spambase-ensemble-v1.csv"),
                         "--receipt", str(RELEASE / "spambase-ensemble-v1"),
                         "--scale", "10000", "--models", "words", "typography",
                         "--fixed-horizon", "2398", "--optimize-weights"]) == 0
    text = capsys.readouterr().out
    assert "weights=72553/112706,40153/112706" in text
    assert "anytime_upper=139277/1000000 fixed_upper=115111/1000000" in text


def test_hand_computed_receipt_and_one_grid_step(tmp_path, capsys):
    # No issuer. At delta 1/3, the two log ceilings are 7/10 and 13/5.
    # Both columns are perfect. The entire cap is 5 * (7/10 + 13/5) / 2.
    raw = b"y,a,b\n0,0,0\n1,1,1\n"
    example = ROOT / "examples/CheckVerifiedBrierRisk.lean"
    cert = {
        "profile": "iid-selected-brier-v1",
        "protocol": {"outcome": "y", "models": ["a", "b"], "delta": "1/3",
                     "scale": 1, "fixed_horizon": None},
        "input_sha256": hashlib.sha256(raw).hexdigest(),
        "proof_sha256": hashlib.sha256(example.read_bytes()).hexdigest(),
        "rows": 2, "selected_model": "a", "selected_index": 0, "mean_brier": "0",
        "bessel_variance": "0", "anytime_upper": "33/4",
    }
    assert run(tmp_path, raw, cert, "--delta", "1/3") == 0
    cert["anytime_upper"] = "8249999/1000000"
    assert run(tmp_path, raw, cert, "--delta", "1/3") == 1
    assert "bound failed verification" in capsys.readouterr().err


@pytest.mark.parametrize("weights", [["0", "0"], ["1", "1"]])
def test_declared_weights_must_be_normalized(tmp_path, weights, capsys):
    cert = report(RAW, replace(BASE, weights=HALF))
    cert["protocol"]["weights"] = weights
    assert run(tmp_path, RAW, cert, "--weights", *weights) == 1
    assert "bound failed verification" in capsys.readouterr().err


@pytest.mark.parametrize("raw", [DIFFERENT, b"y,a,b\n0,1,0\n1,0,1\n", b"y,a,b\n0,1,0\n0,0,1\n"])
def test_honest_minimum_and_no_issuer_source_needed(tmp_path, raw):
    cert = report(raw, replace(BASE, optimize=True))
    (tmp_path / "CheckRisk.lean").write_text("This is deliberately invalid Lean.")
    assert run(tmp_path, raw, cert, "--optimize-weights") == 0


def test_weighted_three_columns(tmp_path):
    raw = b"y,a,b,c\n0,1,0,0\n1,0,1,0\n"
    spec = replace(BASE, models=("a", "b", "c"), weights=(Fraction(0), *HALF))
    stream = tmp_path / "stream.csv"
    stream.write_bytes(raw)
    (tmp_path / "certificate.json").write_text(json.dumps(report(raw, spec)))
    assert checker.main([str(stream), "--receipt", str(tmp_path), "--outcome", "y", "--models",
                         "a", "b", "c", "--scale", "1", "--weights", "0", "1/2", "1/2"]) == 0


def test_marginals_and_digest_do_not_certify_pair_alignment(tmp_path, capsys):
    spec = replace(BASE, weights=HALF)
    cert = report(b"y,a,b\n0,0,1\n0,1,0\n", spec)
    honest = report(RAW, spec)
    assert cert["model_mean_brier"] == honest["model_mean_brier"]
    assert cert["model_anytime_upper"] == honest["model_anytime_upper"]
    assert cert["mean_brier"] == "1/4" and honest["mean_brier"] == "1/2"
    cert["input_sha256"] = honest["input_sha256"]
    assert run(tmp_path, RAW, honest, "--weights", "1/2", "1/2") == 0
    assert run(tmp_path, RAW, cert, "--weights", "1/2", "1/2") == 1
    assert "bound failed verification" in capsys.readouterr().err


def test_valid_blend_is_not_necessarily_optimal(tmp_path, capsys):
    cert = report(DIFFERENT, replace(BASE, weights=HALF))
    cert["protocol"]["weighting"] = "minimize-anytime-upper"
    assert run(tmp_path, DIFFERENT, cert, "--optimize-weights") == 1
    assert "do not minimize" in capsys.readouterr().err


@pytest.mark.parametrize("field,bad", [
    ("model_mean_brier", "0"), ("model_anytime_upper", "0"), ("fixed_hoeffding_upper", "0"),
])
def test_additional_numbers_are_checked(tmp_path, field, bad):
    cert = report(RAW, replace(BASE, weights=HALF, fixed_horizon=2))
    if field.startswith("model_"):
        cert[field]["b"] = bad
    else:
        cert[field] = bad
    assert run(tmp_path, RAW, cert, "--weights", "1/2", "1/2", "--fixed-horizon", "2") == 1


@pytest.mark.parametrize("edit", [
    {"selected_index": 1, "selected_model": "b"},  # the second of two tied columns
    {"bessel_variance": "0"}, {"mean_brier": "0"}, {"anytime_upper": "0"},
    {"rows": 3}, {"mean_brier": "2/4"},
])
def test_lean_rejects_selected_edits(tmp_path, capsys, edit):
    assert run(tmp_path, RAW, report() | edit) == 1
    assert "REJECTED " in capsys.readouterr().err


@pytest.mark.parametrize("raw", [
    b"y,b,a\n0,0,0\n0,1,1\n", b"y,a,a\n0,0,0\n0,1,1\n", RAW[:-1],
    RAW.replace(b"1,1", b"01,1"), RAW.replace(b"1,1", b"2,1"),
    RAW.replace(b"0,1,1", b"2,1,1"), RAW.replace(b"0,1,1", b"0,1"),
    RAW.replace(b"\n", b"\r\n"), RAW.splitlines(keepends=True)[0] + b"0,1,1\n",
])
def test_bad_csv_with_refreshed_digest(tmp_path, capsys, raw):
    cert = report()
    cert["input_sha256"] = hashlib.sha256(raw).hexdigest()
    assert run(tmp_path, raw, cert) == 1
    assert "REJECTED " in capsys.readouterr().err


@pytest.mark.parametrize("edit", [
    {"profile": "iid-ensemble-brier-v1"}, {"input_sha256": "0" * 64}, {"rows": 2.0},
    {"selected_index": False}, {"selected_model": "b"}, {"extra": 0}, {"anytime_upper": "1e9999"},
    {"mean_brier": "1/0"}, {"bessel_variance": None}, {"proof_sha256": "bad"},
])
def test_reject_bad_envelope_before_lean(tmp_path, monkeypatch, edit):
    monkeypatch.setattr(checker, "verify", lambda _: pytest.fail("Bad envelope reached Lean"))
    assert run(tmp_path, RAW, report() | edit) == 1


@pytest.mark.parametrize("args", [
    ["--delta", "1/10"], ["--fixed-horizon", "2"], ["--weights", "1/2", "1/2"],
    ["--expected-sha256", "0" * 64],
])
def test_external_commitment_matters(tmp_path, args):
    assert run(tmp_path, RAW, report(), *args) == 1


def test_same_statistics_different_order_requires_a_pin(tmp_path):
    other = b"y,a,b\n0,1,1\n0,0,0\n"
    cert = report(other)
    assert run(tmp_path, other, cert, "--expected-sha256", hashlib.sha256(RAW).hexdigest()) == 1
    assert run(tmp_path, other, cert) == 0


@pytest.mark.parametrize("edit", [{"scale": True}, {"scale": 2}, {"models": ["b", "a"]},
                                  {"outcome": "label"}, {"fixed_horizon": False}])
def test_untrusted_protocol(tmp_path, edit):
    cert = report()
    cert["protocol"].update(edit)
    assert run(tmp_path, RAW, cert) == 1


def test_duplicate_nested_keys():
    with pytest.raises(ValueError, match="Duplicate"):
        json.loads('{"protocol":{"scale":2,"scale":1}}', object_pairs_hook=checker.unique_object)


@pytest.mark.parametrize("code,output", [(0, b""), (0, b"VERIFIED\njunk\n"), (1, b"VERIFIED\n")])
def test_verifier_process_must_succeed_and_confirm(tmp_path, monkeypatch, code, output):
    fake = subprocess.CompletedProcess([], code, stdout=output, stderr=b"")
    monkeypatch.setattr(checker.subprocess, "run", lambda *_, **__: fake)
    assert run(tmp_path, RAW, report()) == 2


def test_legacy_normalized_request_and_conflicting_product_flag():
    # A checker used from a newer checkout must also accept the dev2 wire format.
    cert = report(RAW)
    args = argparse.Namespace(
        optimize_weights=False, weights=None, method="stitched", fixed_horizon=None,
        outcome="y", scale=1, models=["a", "b"], delta="1/20", expected_sha256=None,
    )
    req = checker.request(args, RAW, cert)
    del req["product"]
    checker.verify(req)
    with pytest.raises(ValueError, match="product method requires a blend"):
        checker.verify(dict(req, product=True, quarter=True))
