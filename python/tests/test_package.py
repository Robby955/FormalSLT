"""Integration tests for an installed wheel. Run with python -I -m pytest python/tests."""

import csv
import hashlib
import json
import subprocess
import sys
from dataclasses import replace
from decimal import Decimal
from fractions import Fraction
from pathlib import Path

import pytest

import formalslt

ROOT = Path(__file__).resolve().parents[2]
SPAM_CSV = ROOT / "benchmark/output/spambase-ensemble-v1.csv"
SPAM_RECEIPT = ROOT / "applications/brier_monitor/generated/spambase-ensemble-v1"
SPAM_DIGEST = "757e108a2ddab42d80e616341e686e5cb1eb9fe4fd4f0b71c4c18f07c3514a29"
SPAM_MODELS = ("words", "typography")
SPAM_OPTIONS = dict(scale=10_000, fixed_horizon=2398, selection="optimize")


def test_selected_rounding_and_ties(tmp_path):
    # Both columns coincide after nearest-even rounding, with a nonalphabetic order.
    report = formalslt.certify(
        [False, True, 0, 1],
        {
            "z": [Decimal("0.05"), Fraction(3, 20), 0.25, 0.35],
            "a": [0, 0.2, 0.2, 0.4],
        },
        scale=10,
    )
    expected = b"outcome,z,a\n0,0,0\n1,2,2\n0,2,2\n1,4,4\n"
    assert report.selected_model == "z"
    assert report.weights is None and report.fixed_upper is None
    assert report.mean_brier == Fraction(26, 100)
    assert report.input_sha256 == hashlib.sha256(expected).hexdigest()
    assert report.verify()
    folder = report.save(tmp_path / "selected")
    assert (folder / "predictions.csv").read_bytes() == expected
    with pytest.raises(FileExistsError):
        report.save(folder)
    with pytest.raises(ValueError, match="Report fields"):
        replace(report, mean_brier=Fraction(0)).verify()


def test_supplied_weights_score_the_blended_forecast(tmp_path):
    weights = (Fraction(1, 4), Fraction(3, 4))
    report = formalslt.certify(
        [0, 1],
        {"first": [0, 1], "second": [1, 0]},
        selection="weighted",
        weights=weights,
    )
    assert report.weights == weights
    assert report.mean_brier == Fraction(9, 16)
    assert report.selected_model is None
    folder = report.save(tmp_path / "weighted")
    reviewed = formalslt.verify(
        folder, models=report.models, selection="weighted", weights=weights
    )
    assert reviewed.mean_brier == report.mean_brier
    assert reviewed.anytime_upper == report.anytime_upper
    with pytest.raises(ValueError, match="weight"):
        formalslt.verify(
            folder, models=report.models, selection="weighted", weights=weights[::-1]
        )


def test_row_shift_preserves_marginals_but_invalidates_blend(tmp_path):
    # Each model is wrong half the time. Aligning the mistakes doubles blend loss.
    options = dict(selection="weighted", weights=(0.5, 0.5), scale=1)
    report = formalslt.certify([0, 0], {"a": [0, 1], "b": [1, 0]}, **options)
    assert report.mean_brier == Fraction(1, 4)
    folder = report.save(tmp_path / "misaligned")
    shifted = b"outcome,a,b\n0,0,0\n0,1,1\n"
    (folder / "predictions.csv").write_bytes(shifted)
    # Bind the receipt to the changed rows so the arithmetic must catch the error.
    path = folder / "certificate.json"
    cert = json.loads(path.read_bytes())
    cert["input_sha256"] = hashlib.sha256(shifted).hexdigest()
    path.write_text(json.dumps(cert), encoding="utf-8")
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(folder, models=("a", "b"), **options)


def test_spambase_fresh_and_published_agree(tmp_path):
    with SPAM_CSV.open(encoding="ascii", newline="") as src:
        rows = list(csv.DictReader(src))
    predictions = {
        name: [Fraction(int(row[name]), 10_000) for row in rows] for name in SPAM_MODELS
    }
    fresh = formalslt.certify(
        (int(row["outcome"]) for row in rows), predictions, **SPAM_OPTIONS
    )
    folder = fresh.save(tmp_path / "fresh")
    assert (folder / "predictions.csv").read_bytes() == SPAM_CSV.read_bytes()
    for source in (folder, SPAM_RECEIPT):
        reviewed = formalslt.verify(
            source,
            models=SPAM_MODELS,
            csv=SPAM_CSV,
            expected_sha256=SPAM_DIGEST,
            **SPAM_OPTIONS,
        )
        assert reviewed.input_sha256 == fresh.input_sha256 == SPAM_DIGEST
        assert reviewed.rows == fresh.rows == 2398
        assert (
            reviewed.weights
            == fresh.weights
            == (Fraction(72553, 112706), Fraction(40153, 112706))
        )
        assert (
            reviewed.mean_brier
            == fresh.mean_brier
            == Fraction(25081715202792665393, 304609365615280000000)
        )
        assert (
            reviewed.anytime_upper == fresh.anytime_upper == Fraction(139277, 1_000_000)
        )
        assert reviewed.fixed_upper == fresh.fixed_upper == Fraction(115111, 1_000_000)


def test_no_issuer_or_proof_needed_in_clean_interpreter(tmp_path):
    # A verifier must work when even importing an issuer module would fail.
    (tmp_path / "certificate.json").write_bytes(
        (SPAM_RECEIPT / "certificate.json").read_bytes()
    )
    program = """
import sys
for name in ("formalslt_iid_risk", "formalslt_ensemble", "formalslt_brier_tabular"):
    sys.modules[name] = None
from formalslt import verify
report = verify(".", models=("words", "typography"), csv=sys.argv[1],
                scale=10000, fixed_horizon=2398, selection="optimize",
                expected_sha256=sys.argv[2])
print(report.anytime_upper)
"""
    result = subprocess.run(
        [sys.executable, "-I", "-c", program, str(SPAM_CSV), SPAM_DIGEST],
        cwd=tmp_path,
        capture_output=True,
        text=True,
        timeout=320,
    )
    assert result.returncode == 0, result.stderr
    assert result.stdout.strip() == "139277/1000000"


def test_checker_rejects_one_grid_step_understatement(tmp_path):
    cert = json.loads((SPAM_RECEIPT / "certificate.json").read_bytes())
    cert["anytime_upper"] = str(
        Fraction(cert["anytime_upper"]) - Fraction(1, 1_000_000)
    )
    (tmp_path / "certificate.json").write_text(json.dumps(cert), encoding="utf-8")
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(
            tmp_path,
            models=SPAM_MODELS,
            csv=SPAM_CSV,
            expected_sha256=SPAM_DIGEST,
            **SPAM_OPTIONS,
        )


@pytest.mark.parametrize(
    "change",
    [
        {"models": SPAM_MODELS[::-1]},
        {"fixed_horizon": 2399},
        {"confidence": 0.9},
        {"scale": 1000},
        {"expected_sha256": "0" * 64},
    ],
)
def test_reviewer_commitment_is_binding(change):
    protocol = dict(models=SPAM_MODELS, expected_sha256=SPAM_DIGEST, **SPAM_OPTIONS)
    with pytest.raises(ValueError, match="Protocol differs|external SHA-256"):
        formalslt.verify(SPAM_RECEIPT, csv=SPAM_CSV, **(protocol | change))


def test_missing_trusted_checker_fails_closed(monkeypatch, tmp_path):
    monkeypatch.setenv("FORMALSLT_ROOT", str(tmp_path))
    with pytest.raises(RuntimeError, match="Missing independent Lean checker"):
        formalslt.verify(SPAM_RECEIPT, models=SPAM_MODELS, csv=SPAM_CSV, **SPAM_OPTIONS)
    with pytest.raises(RuntimeError, match="Missing independent Lean checker"):
        formalslt.certify([0, 1], {"m": [0.1, 0.9]})


@pytest.mark.parametrize(
    ("labels", "predictions", "options"),
    [
        ([0], {"m": [0.1]}, {}),
        ([0, 2], {"m": [0.1, 0.2]}, {}),
        ([1, 0], {"m": [0.5]}, {}),
        ([1, 0], {"m": [0.1, float("nan")]}, {}),
        ([1, 0], {"m": [Decimal("Infinity"), 0]}, {}),
        ([0, 1], {"m": [True, 0.8]}, {}),
        ([1, 0], {"m": [1.01, 0.2]}, {}),
        ([1, 0], {"outcome": [1, 0]}, {}),
        ([1, 0], {"m": [1, 0]}, {"confidence": 1}),
        ([1, 0], {"m": [1, 0]}, {"scale": True}),
        ([1, 0], {"m": [1, 0]}, {"fixed_horizon": 3}),
        ([1, 0], {"m": [1, 0]}, {"selection": "optimize"}),
        ([1, 0], {"m": [1, 0]}, {"selection": "weighted", "weights": [0.5]}),
        ([1, 0], {"m": [1, 0]}, {"weights": [1]}),
    ],
)
def test_invalid_inputs_rejected(labels, predictions, options):
    with pytest.raises(ValueError):
        formalslt.certify(labels, predictions, **options)
