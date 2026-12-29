"""Tightening the endpoint must never silently change a reviewer's procedure."""

import csv
import json
from fractions import Fraction
from pathlib import Path

import pytest

import formalslt

ROOT = Path(__file__).resolve().parents[2]


@pytest.mark.parametrize(
    "selection,weights,cap",
    [
        ("weighted", (Fraction(72553, 112706), Fraction(40153, 112706)), 95262),
        ("optimize", None, 95236),
    ],
)
def test_quarter_spambase(selection, weights, cap, tmp_path):
    src = ROOT / "benchmark/output/spambase-ensemble-v1.csv"
    rows = list(csv.DictReader(src.read_text(encoding="ascii").splitlines()))
    columns = {
        m: [Fraction(int(row[m]), 10000) for row in rows]
        for m in ("words", "typography")
    }
    options = dict(
        scale=10000, selection=selection, weights=weights, fixed_horizon=len(rows)
    )
    result = formalslt.certify(
        [int(r["outcome"]) for r in rows], columns, method="quarter", **options
    )
    assert result.method == "quarter" and result.confidence == Fraction(19, 20)
    assert result.anytime_upper == Fraction(cap, 10**6)
    assert result.weights == (
        weights or (Fraction(63995, 96942), Fraction(32947, 96942))
    )
    folder = result.save(tmp_path / "checked")
    assert not (folder / "CheckRisk.lean").exists()
    with pytest.raises(ValueError, match="certificate"):
        formalslt.verify(folder, models=list(columns), **options)
    checked = formalslt.verify(
        folder, models=list(columns), csv=src, method="quarter", **options
    )
    assert checked == result
    path = folder / "certificate.json"
    obj = json.loads(path.read_bytes())
    obj["anytime_upper"] = str(Fraction(cap - 1, 10**6))
    path.write_text(json.dumps(obj))
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(
            folder, models=list(columns), csv=src, method="quarter", **options
        )


def test_quarter_selected_exact_and_invalid_tie(tmp_path):
    r = formalslt.certify(
        [0, 1] * 500, {"a": [0, 1] * 500, "b": [0, 1] * 500}, method="quarter"
    )
    assert r.selected_model == "a"
    assert r.mean_brier == 0 and r.verify()
    path = r.save(tmp_path / "q") / "certificate.json"
    cert = json.loads(path.read_bytes())
    cert.update(selected_index=1, selected_model="b")
    path.write_text(json.dumps(cert))
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(path.parent, models=("a", "b"), method="quarter")


def test_protocol_cannot_choose_smallest_method_after_observation():
    with pytest.raises(ValueError, match="method"):
        formalslt.certify([0, 1], {"x": [0, 1]}, method="minimum")


def test_unordered_observations_rejected():
    with pytest.raises(ValueError, match="ordered"):
        formalslt.certify({0, 1}, {"x": [0, 1]})
