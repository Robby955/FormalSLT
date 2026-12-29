"""Exercise the installed Python API and verifier with a split error budget."""

import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

import formalslt


def test_one_shot_columns_must_be_independent():
    stream = iter([0, 1, 0, 1])
    with pytest.raises(ValueError, match="iterator"):
        formalslt.certify(stream, {"copy": stream})
    with pytest.raises(ValueError, match="iterator"):
        formalslt.certify([0, 1], {"a": stream, "b": stream})
    # Reusable columns must still work. Neither failed call consumed any rows.
    labels = list(stream)
    copy = formalslt.certify(labels, {"copy": labels})
    assert copy.rows == 4 and copy.mean_brier == 0


def test_mappings_are_not_positional_arguments(tmp_path):
    # Iterating this mapping would reverse the intended weights.
    with pytest.raises(ValueError, match="weights"):
        formalslt.certify(
            [0, 1],
            {"a": [0, 1], "b": [1, 0]},
            selection="weighted",
            weights={0: 1, 1: 0},
        )
    with pytest.raises(ValueError, match="ordered"):
        formalslt.certify_csv(
            tmp_path / "unused.csv", models={"a": 0, "b": 1}, scale=10
        )


RAW = b"outcome,-dash,other\n" + b"0,0,10\n1,0,10\n1,0,10\n" * 100
DIGEST = hashlib.sha256(RAW).hexdigest()
OPTIONS = dict(
    models=("-dash", "other"),
    method="adaptive",
    selection="optimize",
    fixed_horizon=300,
    scale=10,
    expected_sha256=DIGEST,
)


@pytest.fixture(scope="module")
def optimized(tmp_path_factory):
    csv = tmp_path_factory.mktemp("adaptive") / "input.csv"
    csv.write_bytes(RAW)
    return formalslt.certify_csv(csv, **OPTIONS)


def test_csv_commitment_and_canonical_format(tmp_path):
    csv = tmp_path / "input.csv"
    csv.write_bytes(RAW.replace(b"0,0,10", b"0,1,10", 1))
    with pytest.raises(ValueError, match="SHA-256"):
        formalslt.certify_csv(csv, **OPTIONS)
    for data in (
        RAW[:-1],
        RAW.replace(b"\n", b"\r\n"),
        RAW.replace(b"-dash,other", b"other,-dash"),
    ):
        csv.write_bytes(data)
        with pytest.raises(ValueError, match="header|LF"):
            formalslt.certify_csv(csv, models=OPTIONS["models"], scale=10)


def test_malformed_csv_rejected(tmp_path):
    csv = tmp_path / "broken.csv"
    csv.write_bytes(b'outcome,model\n0,"1\n1,2\n')
    with pytest.raises(ValueError, match="Invalid forecast CSV"):
        formalslt.certify_csv(csv, models=["model"], scale=10)


def test_quarter_keeps_its_own_optimum_and_scores(optimized, tmp_path):
    report = optimized
    folder = report.save(tmp_path / "optimized")
    assert (folder / "predictions.csv").read_bytes() == RAW
    assert report.input_sha256 == DIGEST
    children = json.loads((folder / "certificate.json").read_bytes())
    assert report.method == "adaptive" and report.applied_method == "quarter"
    assert report.confidence == Fraction(19, 20)
    assert report.component_confidence == Fraction(39, 40)
    bounds = dict(report.component_bounds)
    for name in ("quarter", "stitched"):
        assert children[name]["protocol"]["delta"] == "1/40"
        assert bounds[name] == Fraction(children[name]["anytime_upper"])
    assert report.anytime_upper == bounds["quarter"] < bounds["stitched"]
    chosen, other = children["quarter"], children["stitched"]
    assert chosen["protocol"]["weights"] != other["protocol"]["weights"]
    assert report.weights == tuple(map(Fraction, chosen["protocol"]["weights"]))
    # The forecasts are always 0 and 1, with two positive labels for every negative.
    w, v = report.weights
    assert report.mean_brier == (2 * w**2 + v**2) / 3
    assert report.fixed_upper == Fraction(chosen["fixed_hoeffding_upper"])
    assert report.fixed_upper != Fraction(other["fixed_hoeffding_upper"])


def test_double_spending_and_losing_child_are_rejected(optimized, tmp_path):
    folder = optimized.save(tmp_path / "budget")
    # Each child is valid at delta=1/40. Together they cannot claim that same budget.
    with pytest.raises(ValueError, match="Protocol differs"):
        formalslt.verify(folder, confidence=Fraction(39, 40), **OPTIONS)
    path = folder / "certificate.json"
    cert = json.loads(path.read_bytes())
    lower = Fraction(cert["stitched"]["anytime_upper"]) - Fraction(1, 10**6)
    assert lower > optimized.anytime_upper
    cert["stitched"]["anytime_upper"] = str(lower)
    path.write_text(json.dumps(cert))
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(folder, **OPTIONS)


@pytest.mark.parametrize(
    "n,forecast,stitched,quarter",
    [(13000, 0, 542112, 542842), (12684, 2, 540543, 540543)],
)
def test_stitched_wins_strictly_or_on_grid_tie(n, forecast, stitched, quarter):
    report = formalslt.certify(
        [0, 1] * (n // 2),
        {"constant": [Fraction(forecast, 1000)] * n},
        scale=1000,
        method="adaptive",
    )
    assert dict(report.component_bounds) == {
        "stitched": Fraction(stitched, 10**6),
        "quarter": Fraction(quarter, 10**6),
    }
    assert report.applied_method == "stitched" and report.selected_model == "constant"
    assert report.anytime_upper == Fraction(stitched, 10**6)


def test_cli_repeated_model_names(optimized, tmp_path):
    folder = optimized.save(tmp_path / "cli")
    result = subprocess.run(
        [
            sys.executable,
            "-I",
            "-m",
            "verify_brier_rows",
            str(folder / "predictions.csv"),
            "--receipt",
            str(folder),
            "--model=-dash",
            "--model=other",
            "--scale",
            "10",
            "--method",
            "adaptive",
            "--optimize-weights",
            "--fixed-horizon",
            "300",
            "--expected-sha256",
            DIGEST,
        ],
        capture_output=True,
        text=True,
        timeout=620,
    )
    assert result.returncode == 0, result.stderr
    assert "VERIFIED iid-ensemble-brier-quarter-v1" in result.stdout
    assert "adaptive delta=1/20 component_delta=1/40" in result.stdout
    assert f"anytime_upper={optimized.anytime_upper}" in result.stdout
    assert f"input_sha256={DIGEST}" in result.stdout


def test_export_rechecks_and_replays_from_receipt(optimized, tmp_path):
    from dataclasses import replace
    from html import unescape
    import shlex

    folder = optimized.save(tmp_path / "receipt")
    target = tmp_path / "summary.html"
    changed = replace(optimized, anytime_upper=Fraction(0))
    with pytest.raises(ValueError, match="Report fields"):
        changed.write_html(target)
    assert not target.exists()
    optimized.write_html(target, title="<script>")
    html = target.read_text(encoding="utf-8")
    assert "97.5%" in html and "95%" in html and DIGEST in html
    assert "&lt;script&gt;" in html
    assert "<script" not in html and "outcome,-dash,other" not in html
    command = unescape(html.split("<pre>")[1].split("</pre>")[0])
    args = shlex.split(command)
    assert args[0] == "formalslt-verify"
    args[0] = str(Path(sys.executable).parent / args[0])
    checked = subprocess.run(
        args, cwd=folder, capture_output=True, text=True, timeout=650, check=True
    )
    assert f"anytime_upper={optimized.anytime_upper}" in checked.stdout
