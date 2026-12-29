#!/usr/bin/env python3
"""Compare v0.5.0 replay and the independent Lean verifier under a shared defect.

After building the issuer and independent verifier, run
    python3 benchmark/brier_verifier_fault.py --out fault-study

The patch is confined to this benchmark process. Neither the release code nor
the CSV nor the generated proofs are edited. This deterministic fixture tests
row binding, not coverage or the frequency of defects in real applications.
"""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import subprocess
import sys
import tempfile
from collections.abc import Iterator
from contextlib import nullcontext, redirect_stderr, redirect_stdout
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import formalslt
import formalslt_ensemble as ensemble
import formalslt_iid_risk as risk

BLEND_ROWS = b"outcome,a,b\n" + b"0,0,0\n0,1,1\n" * 256
SELECTED_ROWS = b"outcome,a,b\n" + b"0,0,1\n1,0,0\n" * 256
OPTIONS = ["--models", "a", "b", "--scale", "1", "--delta", "1/20"]
ORIGINAL_ROWS = risk.prediction_rows


def shifted_rows(raw: bytes, spec: risk.Protocol) -> Iterator[tuple[int, tuple[Fraction, ...]]]:
    """Inject a cyclic off-by-one error in the second forecast column only."""
    rows = list(ORIGINAL_ROWS(raw, spec))
    for i, (y, (a, _)) in enumerate(rows):
        b = rows[(i + 1) % len(rows)][1][1]
        yield y, (a, b)


def run_cli(args: list[str], *, inject: bool, expect_mismatch: bool = False) -> dict:
    target = ensemble if "--weights" in args else risk
    fault = patch.object(target, "prediction_rows", shifted_rows) if inject else nullcontext()
    stdout, stderr = io.StringIO(), io.StringIO()
    with fault, redirect_stdout(stdout), redirect_stderr(stderr):
        status = formalslt.main(args)
    error = stderr.getvalue().strip()
    mismatch = status == 1 and error in {
        "ERROR: replay differs from CheckRisk.lean",
        "ERROR: replay differs from certificate.json",
    }
    accepted = status == 0 and not error
    if (expect_mismatch and not mismatch) or (not expect_mismatch and not accepted):
        raise RuntimeError(
            f"Unexpected result for {args}: exit {status}, {error}, {stdout.getvalue()}"
        )
    return {"exit_code": status, "stdout": stdout.getvalue().strip(), "stderr": error}


def verify_independent(args: list[str], *, expect_mismatch: bool) -> dict:
    """Check the original CSV in a fresh process outside the patched issuer."""
    checker = Path(formalslt.__file__).with_name("verify_brier_rows.py")
    result = subprocess.run(
        [sys.executable, str(checker), *args],
        capture_output=True,
        text=True,
    )
    accepted = result.returncode == 0 and result.stdout.startswith("VERIFIED ")
    mismatch = result.returncode == 1 and (
        "The reported selection, weights, observed score or bound failed verification"
        in result.stderr
    )
    if not (mismatch if expect_mismatch else accepted):
        raise RuntimeError(
            f"Unexpected independent verification result for {args}: "
            f"exit {result.returncode}, {result.stderr}, {result.stdout}"
        )
    return {
        "exit_code": result.returncode,
        "stdout": result.stdout.strip(),
        "stderr": result.stderr.strip(),
    }


def compare(study: Path, raw: bytes, options: list[str]) -> dict:
    study.mkdir()
    csv_path = study / "raw.csv"
    csv_path.write_bytes(raw)
    digest = hashlib.sha256(raw).hexdigest()
    runs = {}
    reports = {}
    args = [str(csv_path), *options]
    for issuer in ("honest", "faulty"):
        target = study / issuer
        runs[f"issue_{issuer}"] = run_cli(
            ["iid-risk", *args, "--out", str(target)], inject=issuer == "faulty"
        )
        verify_args = [*args, "--receipt", str(target)]
        for verifier in ("honest", "faulty"):
            runs[f"verify_{issuer}_with_{verifier}"] = run_cli(
                ["verify-iid-risk", *verify_args],
                inject=verifier == "faulty",
                expect_mismatch=verifier != issuer,
            )
        runs[f"verify_{issuer}_with_independent"] = verify_independent(
            verify_args, expect_mismatch=issuer == "faulty"
        )
        reports[issuer] = json.loads((target / "certificate.json").read_text(encoding="utf-8"))

    honest, faulty = reports["honest"], reports["faulty"]
    for key in ("protocol", "rows", "input_sha256"):
        if honest[key] != faulty[key]:
            raise ValueError(f"Fault unexpectedly changed {key}")
    if honest["input_sha256"] != digest or csv_path.read_bytes() != raw:
        raise ValueError("Input identity changed")
    if not Fraction(faulty["anytime_upper"]) < Fraction(1, 2) < Fraction(honest["anytime_upper"]):
        raise ValueError("Expected the error to change a decision at 1/2")
    if "--weights" in options:
        # The marginals are unchanged. Only the joint errors differ.
        if (honest["model_mean_brier"] != faulty["model_mean_brier"]
                or honest["model_anytime_upper"] != faulty["model_anytime_upper"]
                or honest["model_mean_brier"] != {"a": "1/2", "b": "1/2"}
                or honest["mean_brier"] != "1/2" or faulty["mean_brier"] != "1/4"):
            raise ValueError("Unexpected blend scores")
    else:
        # Column b is wrong on every row. A one-row shift makes it look perfect.
        if (honest["selected_model"] != "a" or faulty["selected_model"] != "b"
                or honest["mean_brier"] != "1/2" or faulty["mean_brier"] != "0"):
            raise ValueError("Unexpected selected model or score")
    return {"options": options, "input_sha256": digest, "runs": runs}


def replay(out: Path) -> None:
    if out.exists():
        raise FileExistsError(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        study = Path(tmp) / "study"
        study.mkdir()
        result = {
            "scope": "Synthetic shared-defect control with v0.5.0 replay and independent Lean checks",
            "injection": "Cyclic shift of b by one row after CSV parsing in faulty runs only",
            "decision": "Report if the anytime upper bound is below 1/2",
            "selected": compare(study / "selected", SELECTED_ROWS, OPTIONS),
            "blend": compare(study / "blend", BLEND_ROWS, [*OPTIONS, "--weights", "1/2", "1/2"]),
        }
        (study / "results.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
        study.rename(out)
    print("Both profiles passed the matched and crossed replay controls.")
    print(f"The independent verifier accepted both honest receipts and rejected both faults. See {out}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new study directory")
    replay(parser.parse_args().out)
