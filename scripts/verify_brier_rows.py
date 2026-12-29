"""Check an integer-grid Brier receipt against raw CSV with a fixed Lean program.

Only the JSON envelope, external commitments and process boundary live here.
Never import the issuer, compute a score, or load code from a receipt directory.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COMMON = {"profile", "protocol", "input_sha256", "proof_sha256", "rows", "mean_brier", "anytime_upper"}
PROTOCOL = {"outcome", "models", "delta", "fixed_horizon", "scale"}
SELECTED = {"selected_index", "selected_model", "bessel_variance"}
BLEND = {"model_mean_brier", "model_anytime_upper"}


def unique_object(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError("Duplicate JSON key")
        obj[key] = value
    return obj


def fields(value, keys, name):
    if not isinstance(value, dict) or value.keys() != keys:
        raise ValueError(f"Missing or unexpected {name} fields")


def rational(value):
    # Lean also checks that the fraction is reduced and printed canonically.
    if not isinstance(value, str) or not re.fullmatch(r"[0-9]{1,4096}(/[1-9][0-9]{0,4095})?", value):
        raise ValueError("Expected an unsigned integer or fraction")
    return value


def request(args: argparse.Namespace, raw: bytes, cert: dict) -> dict:
    ensemble = args.optimize_weights or args.weights is not None
    extra = {"fixed_hoeffding_upper"} if args.fixed_horizon is not None else set()
    if args.method not in ("stitched", "quarter", "product"):
        raise ValueError("Unknown single-report method")
    product = args.method == "product"
    if product and not ensemble:
        raise ValueError("--method product requires --weights or --optimize-weights")
    stitched = args.method == "stitched"
    common = COMMON if stitched else COMMON - {"proof_sha256"}
    fields(cert, common | extra | (BLEND if ensemble else SELECTED), "certificate")
    kind = "ensemble" if ensemble else "selected"
    profile = f"iid-{kind}-brier-v1" if stitched else f"iid-{kind}-brier-{args.method}-v1"
    if cert["profile"] != profile:
        raise ValueError("Wrong risk profile")
    digest = hashlib.sha256(raw).hexdigest()
    if args.expected_sha256 is not None and digest != args.expected_sha256:
        raise ValueError("CSV differs from the external SHA-256 commitment")
    if cert["input_sha256"] != digest:
        raise ValueError("Certificate input SHA-256 differs from the CSV")
    # This field describes the issuer's unused proof file. Only check its syntax.
    if stitched:
        proof_hash = cert["proof_sha256"]
        if not isinstance(proof_hash, str) or not re.fullmatch("[a-f0-9]{64}", proof_hash):
            raise ValueError("Malformed proof digest metadata")
    p = cert["protocol"]
    fields(p, PROTOCOL | ({"weighting", "weights"} if ensemble else set()), "protocol")
    if (type(p["scale"]) is not int or not 0 < args.scale < 10**1024 or p["scale"] != args.scale
            or p["models"] != args.models or p["outcome"] != args.outcome or p["delta"] != args.delta
            or type(p["fixed_horizon"]) is not type(args.fixed_horizon)
            or p["fixed_horizon"] != args.fixed_horizon):
        raise ValueError("Protocol differs from the requested column order, scale, delta or horizon")
    n = cert["rows"]
    if type(n) is not int or n < 2 or (extra and args.fixed_horizon != n):
        raise ValueError("Invalid row count or fixed horizon")
    req = dict(headers=[args.outcome, *args.models], scale=args.scale, delta=rational(args.delta),
               rows=n, text=raw.decode("ascii"), observed=rational(cert["mean_brier"]),
               upper=rational(cert["anytime_upper"]), optimized=args.optimize_weights,
               quarter=args.method == "quarter", product=product,
               fixed=rational(cert["fixed_hoeffding_upper"]) if extra else None,
               selected=None, variance=None, weights=[], scores=[], caps=[])
    if ensemble:
        mode = "minimize-anytime-upper" if args.optimize_weights else "supplied"
        weights = p["weights"]
        if (p["weighting"] != mode or not isinstance(weights, list) or len(weights) != len(args.models)
                or (args.optimize_weights and len(args.models) != 2)
                or (args.weights is not None and weights != args.weights)):
            raise ValueError("Different weighting method or weights")
        req["weights"] = list(map(rational, weights))
        for src, dest in (("model_mean_brier", "scores"), ("model_anytime_upper", "caps")):
            fields(cert[src], set(args.models), src)
            req[dest] = [rational(cert[src][m]) for m in args.models]
    else:
        i = cert["selected_index"]
        if type(i) is not int or not 0 <= i < len(args.models) or cert["selected_model"] != args.models[i]:
            raise ValueError("Invalid selected model or index")
        req.update(selected=i, variance=rational(cert["bessel_variance"]))
    return req


def checker_command():
    """Only use the installed checker or a checkout explicitly trusted by the user."""
    root = os.environ.get("FORMALSLT_ROOT")
    if root is None:
        binary = Path(__file__).resolve().with_name("formalslt") / "bin" / "verify-brier"
        if binary.is_file():
            return [str(binary)], binary.parent
        if Path(__file__).resolve().parent.name == "scripts":
            root = str(ROOT)
    if not root or not Path(root).is_absolute():
        raise RuntimeError(
            "Set FORMALSLT_ROOT to the absolute path of a trusted, built FormalSLT checkout."
        )
    checkout = Path(root)
    source = checkout / "scripts/VerifyBrierRows.lean"
    if not source.is_file() or not (checkout / "lean-toolchain").is_file():
        raise RuntimeError("Missing independent Lean checker in FORMALSLT_ROOT")
    return ["lake", "env", "lean", "--run", str(source)], checkout


def verify(req: dict) -> None:
    cmd, cwd = checker_command()
    try:
        output = subprocess.run(
            cmd, cwd=cwd, input=json.dumps(req, allow_nan=False).encode("ascii"),
            capture_output=True, timeout=300,
        )
    except (OSError, subprocess.TimeoutExpired) as error:
        raise RuntimeError(f"Could not run the Lean checker: {error}") from error
    if output.returncode == 1 and output.stderr.startswith(b"REJECTED "):
        raise ValueError(output.stderr.decode("utf-8", "replace").strip())
    # A pre-product checker may ignore the product flag and check a stitched
    # receipt instead. Require affirmative acknowledgement of the new method.
    expected = b"VERIFIED product\n" if req.get("product") else b"VERIFIED\n"
    if output.returncode != 0 or output.stdout != expected:
        detail = (output.stderr or output.stdout).decode("utf-8", "replace").strip()
        raise RuntimeError(f"Lean checker unavailable or unexpected response. {detail[:500]}")


def checked(args: argparse.Namespace, raw: bytes, cert: dict) -> tuple[dict, dict, dict[str, Fraction]]:
    """Bind both child requests to one protocol. Select only among verified reports."""
    if args.method != "adaptive":
        req = request(args, raw, cert)
        verify(req)
        return cert, req, {args.method: Fraction(req["upper"])}

    fields(cert, {"profile", "stitched", "quarter"}, "adaptive certificate")
    if cert["profile"] != "iid-brier-adaptive-v1":
        raise ValueError("Wrong adaptive risk profile")
    try:
        delta = Fraction(rational(args.delta))
    except ZeroDivisionError as exc:
        raise ValueError("Invalid delta") from exc
    if str(delta) != args.delta or not 0 < delta < 1:
        raise ValueError("Use a reduced delta strictly between zero and one")

    requests = {}
    for method in ("stitched", "quarter"):
        options = argparse.Namespace(**(vars(args) | {"delta": str(delta / 2), "method": method}))
        requests[method] = request(options, raw, cert[method])
    for req in requests.values():
        verify(req)
    # The order above settles endpoint ties in favor of the stitched method.
    bounds = {m: Fraction(req["upper"]) for m, req in requests.items()}
    chosen = min(bounds, key=bounds.__getitem__)
    return cert[chosen], requests[chosen], bounds


def add_arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("csv", type=Path)
    parser.add_argument("--receipt", required=True, type=Path, help="Directory containing certificate.json")
    parser.add_argument("--outcome", default="outcome")
    names = parser.add_mutually_exclusive_group(required=True)
    names.add_argument("--models", nargs="+")
    names.add_argument("--model", dest="single_models", action="append", help="Repeat --model=NAME for names starting with '-'")
    parser.add_argument("--scale", type=int, required=True)
    parser.add_argument("--method", choices=("stitched", "quarter", "adaptive", "product"),
                        default="stitched", help="Product requires a supplied or optimized blend")
    parser.add_argument("--delta", default="1/20", help="Reduced fraction, default 1/20")
    parser.add_argument("--fixed-horizon", type=int)
    parser.add_argument("--expected-sha256", help="Optional independently recorded CSV digest")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--weights", nargs="+", help="One reduced fraction or integer per model")
    mode.add_argument("--optimize-weights", action="store_true", help="Check two-model optimality")
    parser.set_defaults(handler=run)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    add_arguments(parser)
    return run(parser.parse_args(argv))


def run(args: argparse.Namespace) -> int:
    try:
        cert = json.loads((args.receipt / "certificate.json").read_text(encoding="utf-8"),
                          object_pairs_hook=unique_object)
        if getattr(args, "single_models", None):
            args.models = args.single_models
        cert, req, bounds = checked(args, args.csv.read_bytes(), cert)
    except (ValueError, RecursionError) as error:
        print(error, file=sys.stderr)
        return 1
    except (OSError, RuntimeError) as error:
        print(error, file=sys.stderr)
        return 2

    choice = (f"selected={cert['selected_model']}" if req["selected"] is not None
              else f"weights={','.join(req['weights'])}")
    fixed = f" fixed_upper={req['fixed']}" if req["fixed"] else ""
    split = (f" adaptive delta={args.delta} component_delta={req['delta']}"
             f" stitched={bounds['stitched']} quarter={bounds['quarter']}"
             if args.method == "adaptive" else "")
    print(f"VERIFIED {cert['profile']}{split} rows={req['rows']} {choice} "
          f"mean={req['observed']} anytime_upper={req['upper']}{fixed} input_sha256={cert['input_sha256']}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
