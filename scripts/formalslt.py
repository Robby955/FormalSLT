#!/usr/bin/env python3
"""User-facing dispatcher for supported FormalSLT certificate profiles.

The chronological and iid workflows have distinct claims and inputs.
An iid replay requires the original CSV and an independently chosen protocol.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Iterable

import formalslt_certificate as certificate_engine
import formalslt_brier_certificate as tabular_certificate
import formalslt_brier_streaming as streaming_brier
import formalslt_iid_risk as iid_risk
import verify_brier_rows as row_checker
import formalslt_brier_tabular as tabular_brier
import verify_formalslt_brier_tabular as tabular_replay


ROOT = Path(__file__).resolve().parents[1]
PROTOCOL_SCHEMA = "formalslt.certify-protocol.v1"
GJP_INPUT_KIND = "gjp-replay-artifact-directory"
GJP_CLAIM_SCOPE = "posterior-averaged encountered conditional prefix Brier risk"
GJP_COVERAGE_USE = "RETROSPECTIVE_FIXED_CATALOG_ONLY"
DEFAULT_PROTOCOL = (
    ROOT / "applications/brier_monitor/gjp-compact-certificate-protocol-v1.json"
)

QUARTER_SELECTED = "iid-selected-brier-quarter-v1"
QUARTER_ENSEMBLE = "iid-ensemble-brier-quarter-v1"
PRODUCT_ENSEMBLE = "iid-ensemble-brier-product-v1"
ROW_METHODS = {QUARTER_SELECTED: "quarter", QUARTER_ENSEMBLE: "quarter", PRODUCT_ENSEMBLE: "product"}

PROFILE_REGISTRY: dict[str, dict[str, str]] = {
    certificate_engine.PROFILE: {
        "analysis": "brier_monitor",
        "input_kind": GJP_INPUT_KIND,
        "claim_scope": GJP_CLAIM_SCOPE,
        "coverage_use": GJP_COVERAGE_USE,
        "status": "SUPPORTED",
    }
}

AVAILABLE_PROFILES: dict[str, dict[str, str]] = {
    **PROFILE_REGISTRY,
    iid_risk.ENSEMBLE_PROFILE: {
        "analysis": "iid-risk",
        "input_kind": "binary-outcome-forecast-csv",
        "claim_scope": "expected Brier loss of a weighted probability forecast",
        "coverage_use": "IID_ROWS_FIXED_CATALOG",
        "status": "SUPPORTED",
    },
    iid_risk.PROFILE: {
        "analysis": "iid-risk",
        "input_kind": "binary-outcome-forecast-csv",
        "claim_scope": "expected Brier loss of a selected model",
        "coverage_use": "IID_ROWS_FIXED_CATALOG",
        "status": "SUPPORTED",
    },
    tabular_certificate.PROFILE: {
        "analysis": "brier_monitor",
        "input_kind": "chronological-scaled-integer-csv-or-parquet",
        "claim_scope": tabular_brier.CLAIM_QUANTITY,
        "coverage_use": "PROTOCOL_BOUND_PRE_OUTCOME_PREDICTIONS",
        "status": "SUPPORTED",
    },
}


for profile in ROW_METHODS:
    baseline = iid_risk.PROFILE if profile == QUARTER_SELECTED else iid_risk.ENSEMBLE_PROFILE
    AVAILABLE_PROFILES[profile] = dict(AVAILABLE_PROFILES[baseline], analysis="verify-rows")


class ToolError(ValueError):
    """Raised when a command would exceed a registered certificate profile."""


def _require_keys(value: dict[str, Any], expected: set[str], label: str) -> None:
    actual = set(value)
    if actual != expected:
        raise ToolError(
            f"{label} keys mismatch; missing={sorted(expected - actual)}, "
            f"extra={sorted(actual - expected)}"
        )


def _require(actual: Any, expected: Any, label: str) -> None:
    if actual != expected:
        raise ToolError(f"{label} mismatch: expected {expected!r}, got {actual!r}")


def load_protocol(path: Path) -> tuple[dict[str, Any], bytes]:
    try:
        protocol, raw = certificate_engine.load_canonical_json(path, "certificate protocol")
    except certificate_engine.CertificateError as error:
        raise ToolError(str(error)) from error
    _require_keys(
        protocol,
        {
            "analysis",
            "certificate_profile",
            "claim_scope",
            "coverage_use",
            "expected_artifacts",
            "input_kind",
            "protocol_id",
            "schema_version",
        },
        "protocol",
    )
    _require(protocol["schema_version"], PROTOCOL_SCHEMA, "protocol schema")
    profile_name = protocol["certificate_profile"]
    if profile_name not in PROFILE_REGISTRY:
        supported = ", ".join(sorted(PROFILE_REGISTRY))
        raise ToolError(
            f"unsupported certificate profile {profile_name!r}; supported: {supported}"
        )
    profile = PROFILE_REGISTRY[profile_name]
    for key in ("analysis", "input_kind", "claim_scope", "coverage_use"):
        _require(protocol[key], profile[key], f"protocol {key}")
    expected = protocol["expected_artifacts"]
    if not isinstance(expected, dict):
        raise ToolError("protocol expected_artifacts must be an object")
    _require_keys(
        expected,
        {"manifest_sha256", "protocol_sha256", "receipt_sha256", "stream_sha256"},
        "protocol expected_artifacts",
    )
    for key, value in expected.items():
        if not isinstance(value, str) or len(value) != 64 or any(
            character not in "0123456789abcdef" for character in value
        ):
            raise ToolError(f"protocol expected_artifacts.{key} must be lowercase SHA-256")
    if not isinstance(protocol["protocol_id"], str) or not protocol["protocol_id"]:
        raise ToolError("protocol_id must be a nonempty string")
    return protocol, raw


def validate_profile_artifacts(
    protocol: dict[str, Any], artifacts: dict[str, Any]
) -> None:
    expected = protocol["expected_artifacts"]
    actual = {
        "manifest_sha256": artifacts["manifest_sha256"],
        "protocol_sha256": artifacts["receipt"].get("protocol_sha256"),
        "receipt_sha256": artifacts["receipt_sha256"],
        "stream_sha256": artifacts["stream_sha256"],
    }
    for key, expected_value in expected.items():
        _require(actual[key], expected_value, f"profile artifact {key}")


def _output_paths(directory: Path) -> tuple[Path, Path]:
    return directory / "gjp-certificate-v1.json", directory / "gjp-monitor-trace-v1.json"


def _protocol_schema(path: Path) -> str:
    if path.suffix.lower() in {".yaml", ".yml"}:
        try:
            protocol, _raw = tabular_brier.load_protocol(path)
        except tabular_brier.PreparationError as error:
            raise ToolError(str(error)) from error
        return str(protocol["schema_version"])
    try:
        raw = path.read_bytes()
        protocol = json.loads(raw.decode("utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as error:
        raise ToolError(f"cannot read protocol schema: {path}") from error
    if not isinstance(protocol, dict) or not isinstance(protocol.get("schema_version"), str):
        raise ToolError("protocol must contain a string schema_version")
    return protocol["schema_version"]


def certify(args: argparse.Namespace) -> int:
    schema = _protocol_schema(args.protocol)
    if schema == tabular_brier.PROTOCOL_SCHEMA:
        try:
            certificate_path = tabular_certificate.issue(
                args.protocol, args.data, args.out.resolve()
            )
            certificate = tabular_certificate.verify(certificate_path)
        except tabular_certificate.CertificateError as error:
            raise ToolError(str(error)) from error
        print("FormalSLT compact Brier certificate: PASS")
        print(f"Observed Brier loss:                {certificate['statistics']['posterior_empirical_brier_risk']}")
        print(f"Certified upper bound:              {certificate['claim']['upper_bound']}")
        print("Continuous monitoring:              allowed")
        print("Post-data model selection:           accounted for")
        print(f"Prediction provenance:              {certificate['data']['provenance']['tier']}")
        print("Independent data replay:             PASS")
        print("Lean kernel:                         PASS")
        print(f"Wrote:                               {certificate_path}")
        return 0
    if schema != PROTOCOL_SCHEMA:
        raise ToolError(f"unsupported protocol schema: {schema!r}")
    protocol, _raw = load_protocol(args.protocol)
    if protocol["input_kind"] != GJP_INPUT_KIND:
        raise ToolError(f"unsupported input kind: {protocol['input_kind']}")
    try:
        artifacts = certificate_engine.validate_artifacts(args.data)
        certificate_engine.validate_tracked_replay_pins(artifacts)
    except certificate_engine.CertificateError as error:
        raise ToolError(str(error)) from error
    validate_profile_artifacts(protocol, artifacts)

    output = args.out.resolve()
    certificate_path, trace_path = _output_paths(output)
    existing = [path for path in (certificate_path, trace_path) if path.exists()]
    if existing:
        raise ToolError(
            "refusing to overwrite existing output: " + ", ".join(str(path) for path in existing)
        )
    output.mkdir(parents=True, exist_ok=True)
    issue_args = argparse.Namespace(
        artifacts=args.data,
        out_certificate=certificate_path,
        out_trace=trace_path,
        run_lean=True,
        skip_tracked_pin_check=False,
    )
    try:
        return certificate_engine.issue(issue_args)
    except certificate_engine.CertificateError as error:
        raise ToolError(str(error)) from error


def _read_receipt(path: Path) -> dict[str, Any]:
    try:
        value, _ = certificate_engine.load_canonical_json(path, "certificate")
    except (certificate_engine.CertificateError, ValueError, RecursionError) as error:
        raise ToolError(f"cannot read certificate: {error}") from error
    if "profile" in value and "certificate_profile" in value:
        raise ToolError("ambiguous certificate profile")
    return value


def verify(args: argparse.Namespace) -> int:
    receipt = _read_receipt(args.certificate)
    if receipt.get("profile") in tuple(ROW_METHODS):
        method = ROW_METHODS[receipt["profile"]]
        raise ToolError(f"use verify-rows with --method {method}, the original CSV, "
                        "prespecified options and --receipt pointing to the directory")
    if receipt.get("profile") in (iid_risk.PROFILE, iid_risk.ENSEMBLE_PROFILE):
        raise ToolError(
            "use verify-iid-risk with the original CSV, prespecified model columns "
            "and options, and --receipt pointing to the receipt directory"
        )
    if receipt.get("certificate_profile") == tabular_certificate.PROFILE:
        if args.skip_lean:
            raise ToolError("--skip-lean is not supported for compact tabular certificates")
        try:
            certificate = tabular_certificate.verify(
                args.certificate, args.protocol, args.data
            )
        except tabular_certificate.CertificateError as error:
            raise ToolError(str(error)) from error
        replay = "PASS" if args.protocol is not None else "NOT RERUN"
        print("FormalSLT compact Brier certificate: PASS")
        print(f"Certified upper bound:              {certificate['claim']['upper_bound']}")
        print(f"Independent data replay:            {replay}")
        print("Lean kernel:                         PASS")
        return 0
    trace = args.trace or args.certificate.with_name("gjp-monitor-trace-v1.json")
    verify_args = argparse.Namespace(
        certificate=args.certificate,
        trace=trace,
        artifacts=args.data,
        skip_lean=args.skip_lean,
    )
    try:
        return certificate_engine.verify(verify_args)
    except certificate_engine.CertificateError as error:
        raise ToolError(str(error)) from error


def _receipt_number(text: object) -> Fraction:
    # Issuers store ratios as unsigned integers or numerator/denominator.
    if not isinstance(text, str) or not re.fullmatch(r"[0-9]+(?:/[1-9][0-9]*)?", text):
        raise ValueError("invalid receipt number")
    return Fraction(text)


def _show_iid(value: dict[str, Any]) -> None:
    """Display reported numbers only. No replay or proof checking takes place."""
    try:
        rows = value["rows"]
        protocol = value["protocol"]
        models = protocol["models"]
        if type(rows) is not int or rows < 2 or not isinstance(models, list) or not models:
            raise ValueError
        if not all(isinstance(name, str) and name for name in models):
            raise ValueError
        if len(set(models)) != len(models):
            raise ValueError
        if value["profile"] in (iid_risk.PROFILE, QUARTER_SELECTED):
            selected = value["selected_model"]
            if selected not in models or models.index(selected) != value["selected_index"]:
                raise ValueError
            choice = "Selected model: " + json.dumps(selected)
        else:
            weights = protocol["weights"]
            if not isinstance(weights, list) or len(weights) != len(models):
                raise ValueError
            if sum(map(_receipt_number, weights)) != 1:
                raise ValueError
            choice = "Model weights: " + json.dumps(dict(zip(models, weights)))
        mean = _receipt_number(value["mean_brier"])
        upper = _receipt_number(value["anytime_upper"])
        delta = _receipt_number(protocol["delta"])
        if mean > 1 or not 0 < delta < 1:
            raise ValueError
        fixed = (_receipt_number(value["fixed_hoeffding_upper"])
                 if "fixed_hoeffding_upper" in value else None)
        observed_text = f"{float(mean):.6f} (rounded)"
        upper_text = f"{float(upper):.6f} ({upper})"
        if fixed is not None:
            fixed_text = f"{float(fixed):.6f} ({fixed})"
    except (KeyError, TypeError, ValueError, ArithmeticError) as error:
        raise ToolError("malformed iid risk receipt") from error

    print(f"Profile: {value['profile']} (summary only, not verified)")
    print(f"Observations: {rows}")
    print(choice)
    print(f"Observed Brier loss: {observed_text}")
    print(f"Anytime upper bound: {upper_text} at delta {delta}")
    if fixed is not None:
        print(f"Fixed-horizon upper bound: {fixed_text} (separate guarantee)")
    method = ROW_METHODS.get(value["profile"])
    command = f"verify-rows --method {method}" if method else "verify-iid-risk"
    print(f"Run {command} with the original CSV and protocol to verify.")


def show(args: argparse.Namespace) -> int:
    value = _read_receipt(args.certificate)
    if value.get("profile") in (iid_risk.PROFILE, iid_risk.ENSEMBLE_PROFILE, *ROW_METHODS):
        _show_iid(value)
        return 0
    if value.get("certificate_profile") == tabular_certificate.PROFILE:
        print(f"Profile:                 {value['certificate_profile']}")
        print(f"Observations:            {value['data']['observations']}")
        print(f"Observed Brier loss:     {value['statistics']['posterior_empirical_brier_risk']}")
        print(f"Certified upper bound:   {value['claim']['upper_bound']}")
        print(f"Provenance:              {value['data']['provenance']['tier']}")
        print(f"Independent replay:      {value['replay']['independent_replay']}")
        print(f"Lean kernel:             {value['kernel']['result']}")
        return 0
    if value.get("profile") != certificate_engine.PROFILE:
        raise ToolError("unsupported certificate profile")
    try:
        return certificate_engine.show(argparse.Namespace(certificate=args.certificate))
    except certificate_engine.CertificateError as error:
        raise ToolError(str(error)) from error


def profiles(args: argparse.Namespace) -> int:
    if args.json:
        print(json.dumps(AVAILABLE_PROFILES, indent=2, sort_keys=True))
        return 0
    for name, profile in sorted(AVAILABLE_PROFILES.items()):
        print(f"{name}\t{profile['status']}\t{profile['input_kind']}")
    return 0


def prepare(args: argparse.Namespace) -> int:
    if args.out.exists():
        raise ToolError(f"refusing to overwrite existing output: {args.out}")
    try:
        preparation = tabular_brier.prepare(args.protocol, args.data)
        tabular_brier.atomic_write(args.out, tabular_brier.canonical_json_bytes(preparation))
    except tabular_brier.PreparationError as error:
        raise ToolError(str(error)) from error
    statistics = preparation["statistics"]
    print("FormalSLT tabular preparation")
    print(f"Observations:                {preparation['data']['observations']}")
    print(f"Observed Brier loss:         {statistics['posterior_empirical_brier_risk']}")
    print(f"Candidate boundary upper:   {preparation['candidate']['boundary_upper']}")
    print("Certificate verification:   NOT ISSUED")
    print(f"Wrote:                       {args.out}")
    return 0


def verify_preparation(args: argparse.Namespace) -> int:
    try:
        preparation = tabular_replay.verify(args.preparation, args.protocol, args.data)
    except tabular_replay.ReplayError as error:
        raise ToolError(str(error)) from error
    print("FormalSLT tabular replay:     PASS")
    print(f"Observations:                 {preparation['data']['observations']}")
    print(
        "Observed Brier loss:        "
        + preparation["statistics"]["posterior_empirical_brier_risk"]
    )
    print("Certificate verification:    NOT ISSUED")
    return 0


def monitor(args: argparse.Namespace) -> int:
    if args.out.exists():
        raise ToolError(f"refusing to overwrite existing output: {args.out}")
    try:
        trace = streaming_brier.replay(
            args.protocol,
            args.data,
            every=args.every,
        )
        tabular_brier.atomic_write(
            args.out,
            tabular_brier.canonical_json_bytes(trace),
        )
    except (streaming_brier.StreamingMonitorError, tabular_brier.PreparationError) as error:
        raise ToolError(str(error)) from error
    selected = trace["final"]["selected"]
    print("FormalSLT incremental Brier monitor")
    print(f"Observations:                 {trace['data']['observations']}")
    print(f"Selected model:              {selected['model_id']}")
    print(f"Observed Brier loss:         {selected['empirical_brier_risk']}")
    print(f"Preview upper boundary:      {selected['boundary_upper']}")
    print("Certificate verification:    NOT ISSUED")
    print(f"Wrote:                        {args.out}")
    return 0


def monitor_certify(args: argparse.Namespace) -> int:
    """Select on the observed prefix, freeze that posterior, and certify it."""

    output = args.out.resolve()
    if output.exists():
        raise ToolError(f"refusing to overwrite existing output: {output}")
    try:
        monitor_state = streaming_brier.load_monitor(args.protocol, args.data)
        frozen = monitor_state.freeze_selected_protocol()
    except (streaming_brier.StreamingMonitorError, tabular_brier.PreparationError) as error:
        raise ToolError(str(error)) from error

    output.parent.mkdir(parents=True, exist_ok=True)
    staging_root = Path(
        tempfile.mkdtemp(prefix=f".{output.name}.monitor-certify.", dir=output.parent)
    )
    bundle = staging_root / "bundle"
    selected_protocol_path = staging_root / "selected-protocol.json"
    try:
        tabular_brier.atomic_write(selected_protocol_path, frozen.raw)
        certificate_path = tabular_certificate.issue(
            selected_protocol_path,
            args.data,
            bundle,
        )
        certificate = tabular_certificate.verify(
            certificate_path,
            selected_protocol_path,
            args.data,
        )
        if certificate["protocol"]["sha256"] != frozen.record[
            "selected_protocol_sha256"
        ]:
            raise ToolError("issued certificate does not bind the frozen protocol")
        if certificate["data"]["normalized_stream_sha256"] != frozen.record[
            "normalized_stream_sha256"
        ]:
            raise ToolError("issued certificate does not bind the selected stream")
        selection_record = {
            **frozen.record,
            "certificate_file": tabular_certificate.CERTIFICATE_NAME,
            "certificate_sha256": tabular_brier.sha256_file(certificate_path),
        }
        tabular_brier.atomic_write(
            bundle / "selection.json",
            tabular_brier.canonical_json_bytes(selection_record),
        )
        os.replace(bundle, output)
    except (OSError, tabular_certificate.CertificateError) as error:
        raise ToolError(str(error)) from error
    finally:
        shutil.rmtree(staging_root, ignore_errors=True)

    selected = certificate["statistics"]
    print("FormalSLT selected-model Brier certificate: PASS")
    print(f"Observations:                       {certificate['data']['observations']}")
    print(f"Selected model:                    {frozen.record['selected_model']}")
    print(
        "Observed Brier loss:                "
        f"{selected['posterior_empirical_brier_risk']}"
    )
    print(f"Certified upper bound:              {certificate['claim']['upper_bound']}")
    print("Independent data replay:             PASS")
    print("Lean kernel:                         PASS")
    print(f"Wrote:                               {output / tabular_certificate.CERTIFICATE_NAME}")
    return 0


def parser() -> argparse.ArgumentParser:
    root = argparse.ArgumentParser(
        prog="formalslt",
        description="Issue and verify registered FormalSLT statistical certificates.",
    )
    commands = root.add_subparsers(dest="command", required=True)

    iid_risk.register(commands)
    row_checker.add_arguments(commands.add_parser(
        "verify-rows", allow_abbrev=False,
        help="check iid Brier claims from the original integer CSV using a fixed Lean program",
    ))

    profiles_parser = commands.add_parser("profiles", help="list theorem-backed profiles")
    profiles_parser.add_argument("--json", action="store_true")
    profiles_parser.set_defaults(handler=profiles)

    prepare_parser = commands.add_parser(
        "prepare",
        help="prepare exact CSV or Parquet Brier summaries without claiming certification",
    )
    prepare_parser.add_argument("protocol", type=Path)
    prepare_parser.add_argument("data", type=Path)
    prepare_parser.add_argument("--out", type=Path, required=True)
    prepare_parser.set_defaults(handler=prepare)

    replay_parser = commands.add_parser(
        "verify-preparation",
        help="independently replay a tabular preparation",
    )
    replay_parser.add_argument("preparation", type=Path)
    replay_parser.add_argument("protocol", type=Path)
    replay_parser.add_argument("data", type=Path)
    replay_parser.set_defaults(handler=verify_preparation)

    monitor_parser = commands.add_parser(
        "monitor",
        help="replay a tabular stream incrementally without claiming certification",
    )
    monitor_parser.add_argument("protocol", type=Path)
    monitor_parser.add_argument("data", type=Path)
    monitor_parser.add_argument("--every", type=int, default=100)
    monitor_parser.add_argument("--out", type=Path, required=True)
    monitor_parser.set_defaults(handler=monitor)

    monitor_certify_parser = commands.add_parser(
        "monitor-certify",
        help="select the live winner, freeze its posterior, and issue a certificate",
    )
    monitor_certify_parser.add_argument("protocol", type=Path)
    monitor_certify_parser.add_argument("data", type=Path)
    monitor_certify_parser.add_argument("--out", type=Path, required=True)
    monitor_certify_parser.set_defaults(handler=monitor_certify)

    certify_parser = commands.add_parser("certify", help="issue a registered certificate")
    certify_parser.add_argument("protocol", type=Path, nargs="?", default=DEFAULT_PROTOCOL)
    certify_parser.add_argument("data", type=Path, help="profile-specific input")
    certify_parser.add_argument("--out", type=Path, required=True)
    certify_parser.set_defaults(handler=certify)

    verify_parser = commands.add_parser("verify", help="verify an issued certificate")
    verify_parser.add_argument("certificate", type=Path)
    verify_parser.add_argument("--trace", type=Path)
    verify_parser.add_argument("--data", type=Path, help="optional full artifact binding")
    verify_parser.add_argument("--protocol", type=Path, help="protocol for independent tabular replay")
    verify_parser.add_argument("--skip-lean", action="store_true")
    verify_parser.set_defaults(handler=verify)

    show_parser = commands.add_parser("show", help="display a receipt without verifying it")
    show_parser.add_argument("certificate", type=Path)
    show_parser.set_defaults(handler=show)
    return root


def main(argv: Iterable[str] | None = None) -> int:
    args = parser().parse_args(list(argv) if argv is not None else None)
    try:
        return int(args.handler(args))
    except ToolError as error:
        print(f"ERROR: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
