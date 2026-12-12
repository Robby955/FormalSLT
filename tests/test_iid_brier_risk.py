import csv
import hashlib
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import formalslt_iid_risk as risk
from formalslt import main

CSV = b'outcome,"a,1",b\n0,0.125,0\n1,1/4,1\n0,0.5,1\n'
SPEC = risk.Protocol("outcome", ("a,1", "b"), Fraction(1, 20), None, 3)


def test_csv_moments_and_model_selection():
    result, _ = risk.analyze(CSV, SPEC)
    losses = [Fraction(1, 64), Fraction(9, 16), Fraction(1, 4)]
    mean = sum(losses) / 3
    assert result["selected_model"] == "a,1"
    assert Fraction(result["mean_brier"]) == mean
    assert Fraction(result["bessel_variance"]) == sum((s - mean) ** 2 for s in losses) / 2
    assert result["input_sha256"] == hashlib.sha256(CSV).hexdigest()


@pytest.mark.parametrize("rows", [
    b'outcome,b,b\n0,0,0\n1,1,1\n',
    b'outcome,b\n1,1\n',
    b'outcome,b\n0,0.5,1\n1,0.5,1\n',
    b'outcome,b\n0,0.5\n2,0.5\n',
    b'outcome,b\n0,0.5\n1,NaN\n',
    b'outcome,b\n0,0.5\n1,-0.1\n',
    b'outcome,b\n0,0.5\n1,1.1\n',
    b'outcome,b\n0,0.5\n1,\n',
])
def test_reject_invalid_predictions(rows):
    with pytest.raises(ValueError):
        risk.analyze(rows, risk.Protocol("outcome", ("b",), Fraction(1, 20), None, None))


def test_exact_tie_uses_catalog_order():
    rows = b"outcome,a,b\n0,1/4,0.25\n1,3/4,0.75\n"
    result, _ = risk.analyze(rows, risk.Protocol("outcome", ("b", "a"), SPEC.delta, None, None))
    assert result["selected_model"] == "b"
    assert Fraction(result["mean_brier"]) == Fraction(1, 16)


@pytest.mark.parametrize("models,delta,scale", [
    (("b", "b"), "1/20", None), (("outcome",), "1/20", None),
    (("b",), "0", None), (("b",), "1", None), (("b",), "1/20", 0),
])
def test_reject_invalid_protocols(models, delta, scale):
    with pytest.raises(ValueError):
        risk.Protocol("outcome", models, Fraction(delta), scale, None)


def test_fixed_horizon_must_match_and_scaled_inputs_must_be_integers():
    with pytest.raises(ValueError, match="horizon"):
        risk.analyze(CSV, risk.Protocol("outcome", SPEC.models, SPEC.delta, None, 2))
    with pytest.raises(ValueError, match="invalid forecast"):
        risk.analyze(CSV, risk.Protocol("outcome", SPEC.models, SPEC.delta, 8, None))


def test_single_model_zero_variance_and_source_replay(tmp_path):
    path = tmp_path / "evaluation.csv"
    path.write_bytes(b"outcome,b\n1,1\n0,0\n")
    receipt = tmp_path / "receipt"
    args = [str(path), "--models", "b"]
    assert main(["iid-risk", *args, "--out", str(receipt)]) == 0
    report = json.loads((receipt / "certificate.json").read_text())
    assert report["bessel_variance"] == report["mean_brier"] == "0"
    assert "fixed_hoeffding_upper" not in report
    assert main(["verify-iid-risk", *args, "--receipt", str(receipt)]) == 0
    path.write_bytes(b"outcome,b\n0,0\n1,1\n")
    assert main(["verify-iid-risk", *args, "--receipt", str(receipt)]) == 1
    assert main(["iid-risk", *args, "--out", str(receipt)]) == 1


def test_kernel_rejects_lowered_endpoint(tmp_path):
    report, proof = risk.analyze(CSV, SPEC)
    cap = risk.lit(Fraction(report["anytime_upper"]))
    path = tmp_path / "Lowered.lean"
    path.write_text(proof)
    risk.check_lean(path)
    assert cap in proof
    path.write_text(proof.replace(cap, "(0 : ℝ)"))
    with pytest.raises(ValueError, match="Lean rejected"):
        risk.check_lean(path)


def test_occupancy_replay_and_verification(tmp_path):
    bundle = tmp_path / "occupancy"
    subprocess.run([sys.executable, str(ROOT / "benchmark/occupancy_iid_certificate.py"),
                    "--out", str(bundle)], check=True)
    receipt = bundle / "receipt"
    predictions = bundle / "predictions.csv"
    published = ROOT / "applications/brier_monitor/generated/occupancy-iid-risk-v1"
    for name in ("certificate.json", "CheckRisk.lean"):
        assert (receipt / name).read_bytes() == (published / name).read_bytes()
    result = json.loads((receipt / "certificate.json").read_text())
    names = result["protocol"]["models"]
    args = [str(predictions), "--models", *names, "--scale", "65535", "--fixed-horizon", "4096",
            "--receipt", str(receipt)]
    assert main(["verify-iid-risk", *args]) == 0
    assert result["input_sha256"] == "4c535644fc385a46f46903ffc768af99b8b32eb5c23937f87b26d1b5502b0e0e"
    assert result["selected_model"] == "logistic_all_sensor"
    assert Fraction(result["anytime_upper"]) == Fraction("0.096132")
    assert Fraction(result["fixed_hoeffding_upper"]) == Fraction("0.083555")
    with predictions.open(newline="") as source:
        losses = [(Fraction(int(row["logistic_all_sensor"]), 65535) - int(row["outcome"])) ** 2
                  for row in csv.DictReader(source)]
    assert len(losses) == 4096
    assert Fraction(result["mean_brier"]) == sum(losses) / len(losses)
    check = receipt / "CheckRisk.lean"
    check.write_text(check.read_text().replace("#print axioms", "--"))
    assert main(["verify-iid-risk", *args]) == 1
