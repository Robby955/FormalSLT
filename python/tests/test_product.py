"""Product-posterior limits, protocol isolation and independent receipt checks."""

import json
import subprocess
from fractions import Fraction
from pathlib import Path

import pytest

import formalslt
import verify_brier_rows as checker


def test_product_requires_a_blend(tmp_path, capsys):
    with pytest.raises(ValueError, match="weighted.*optimize"):
        formalslt.certify([0, 1], {"a": [0, 1]}, method="product")
    csv = tmp_path / "predictions.csv"
    csv.write_bytes(b"outcome,a\n0,0\n1,1\n")
    (tmp_path / "certificate.json").write_text("{}")
    assert (
        checker.main(
            [
                str(csv),
                "--receipt",
                str(tmp_path),
                "--models",
                "a",
                "--scale",
                "1",
                "--method",
                "product",
            ]
        )
        == 1
    )
    assert "--weights or --optimize-weights" in capsys.readouterr().err


def test_product_optimized_rounded_quadratic(tmp_path, capsys):
    # For constant forecasts 0 and 1, the cross product vanishes. The
    # diagonal sample variances are both (2/9) * 300/299.
    report = formalslt.certify(
        [0, 1, 1] * 100,
        {"a": [0] * 300, "b": [1] * 300},
        selection="optimize",
        method="product",
        scale=1,
        fixed_horizon=300,
    )
    a, cross, b = 751235, 50962, 417902  # Quadratic coefficients in millionths.
    w = Fraction(b - cross, a - 2 * cross + b)
    assert report.weights == (w, 1 - w)
    assert report.mean_brier == (2 * w**2 + (1 - w) ** 2) / 3
    assert report.method == report.applied_method == "product"
    assert report.component_confidence == report.confidence == Fraction(19, 20)
    assert report.component_bounds == (("product", Fraction(291737, 10**6)),)
    assert report.anytime_upper == Fraction(291737, 10**6)
    assert report.fixed_upper == Fraction(314980, 10**6)
    folder = report.save(tmp_path / "optimized")
    html = report.write_html(folder / "report.html").read_text(encoding="utf-8")
    assert "Product limit" in html and "--method product" in html
    assert (
        checker.main(
            [
                str(folder / "predictions.csv"),
                "--receipt",
                str(folder),
                "--models",
                "a",
                "b",
                "--scale",
                "1",
                "--fixed-horizon",
                "300",
                "--method",
                "product",
                "--optimize-weights",
            ]
        )
        == 0
    )
    assert "VERIFIED iid-ensemble-brier-product-v1" in capsys.readouterr().out


def test_product_supplied_weights_and_tampering(tmp_path):
    # The zero-weight column still counts toward the declared catalog.
    options = dict(
        selection="weighted",
        weights=(Fraction(1, 4), Fraction(3, 4), 0),
        scale=1,
        fixed_horizon=300,
    )
    report = formalslt.certify(
        [0, 1, 1] * 100,
        {"a": [0] * 300, "b": [1] * 300, "c": [0] * 300},
        method="product",
        **options,
    )
    assert report.weights == options["weights"]
    assert report.mean_brier == Fraction(11, 48)
    assert report.anytime_upper == Fraction(307301, 10**6)
    # The fixed-horizon comparator must still use all nine ordered pairs.
    assert report.fixed_upper == Fraction(329220, 10**6)
    folder = report.save(tmp_path / "weighted")
    assert (
        formalslt.verify(folder, models=report.models, method="product", **options)
        == report
    )
    for method in ("stitched", "quarter", "adaptive"):
        with pytest.raises(ValueError, match="certificate|profile"):
            formalslt.verify(folder, models=report.models, method=method, **options)
    path = folder / "certificate.json"
    cert = json.loads(path.read_bytes())
    cert["anytime_upper"] = str(report.anytime_upper - Fraction(1, 10**6))
    path.write_text(json.dumps(cert), encoding="ascii")
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(folder, models=report.models, method="product", **options)


def test_product_rejects_relabelled_quarter_bound(tmp_path):
    options = dict(models=("words", "typography"), scale=10000, selection="optimize")
    csv = (
        Path(__file__).resolve().parents[2]
        / "benchmark/output/spambase-ensemble-v1.csv"
    )
    quarter = formalslt.certify_csv(csv, method="quarter", **options)
    product = formalslt.certify_csv(csv, method="product", **options)
    assert product.anytime_upper == Fraction(93642, 10**6) < quarter.anytime_upper
    assert product.weights == (Fraction(63578, 96193), Fraction(32615, 96193))
    folder = quarter.save(tmp_path / "quarter")
    with pytest.raises(ValueError, match="profile"):
        formalslt.verify(folder, method="product", **options)
    path = folder / "certificate.json"
    cert = json.loads(path.read_bytes())
    cert["profile"] = "iid-ensemble-brier-product-v1"
    path.write_text(json.dumps(cert), encoding="ascii")
    with pytest.raises(ValueError, match="REJECTED"):
        formalslt.verify(folder, method="product", **options)


def test_product_requires_explicit_checker_acknowledgement(monkeypatch):
    # Older Lean binaries may ignore extra request fields and check another method.
    monkeypatch.setattr(checker, "checker_command", lambda: (["legacy"], None))
    monkeypatch.setattr(
        checker.subprocess,
        "run",
        lambda *a, **kw: subprocess.CompletedProcess(a, 0, b"VERIFIED\n", b""),
    )
    with pytest.raises(RuntimeError, match="unexpected response"):
        checker.verify({"product": True})
