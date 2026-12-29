"""Issue a report from probability arrays, or check it with an independent protocol."""

from __future__ import annotations

from csv import Error as CSVError
import hashlib
import json
import re
from argparse import Namespace
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field
from decimal import Decimal
from fractions import Fraction
from numbers import Real
from pathlib import Path
from typing import Literal

import verify_brier_rows as checker

Number = float | int | Decimal | Fraction
Method = Literal["stitched", "quarter", "adaptive", "product"]
Selection = Literal["best", "optimize", "weighted"]


def _number(value: object, label: str) -> Fraction:
    # Parse a scalar's displayed decimal, including NumPy floats. Never coerce arrays.
    if isinstance(value, (Real, Decimal)) and not isinstance(value, bool):
        try:
            return Fraction(str(value))
        except (ValueError, ZeroDivisionError):
            pass
    raise ValueError(f"{label} must be a finite real number")


@dataclass(frozen=True)
class _Protocol:
    models: tuple[str, ...]
    scale: int
    delta: Fraction
    selection: Selection
    weights: tuple[Fraction, ...] | None
    fixed_horizon: int | None
    method: Method

    def options(self, digest: str | None) -> Namespace:
        return Namespace(
            outcome="outcome",
            method=self.method,
            models=list(self.models),
            scale=self.scale,
            delta=str(self.delta),
            fixed_horizon=self.fixed_horizon,
            optimize_weights=self.selection == "optimize",
            weights=None if self.weights is None else [str(w) for w in self.weights],
            expected_sha256=digest,
        )


def _protocol(
    models: Sequence[str],
    scale: int,
    confidence: Number,
    selection: Selection,
    weights: Sequence[Number] | None,
    fixed_horizon: int | None,
    method: Method,
) -> _Protocol:
    if method not in ("stitched", "quarter", "adaptive", "product"):
        raise ValueError(
            "method must be 'stitched', 'quarter', 'adaptive' or 'product'"
        )
    if isinstance(models, (str, bytes, set, frozenset, Mapping)):
        raise ValueError("Supply an ordered sequence of model names")
    names = tuple(models)
    if not names or not all(
        isinstance(n, str) and re.fullmatch(r"[a-zA-Z0-9_-]+", n) for n in names
    ):
        raise ValueError(
            "Use nonempty model names with ASCII letters, digits, '-' or '_'"
        )
    if len(set(names)) != len(names) or "outcome" in names:
        raise ValueError("Use unique model names distinct from 'outcome'")
    if type(scale) is not int or not 1 <= scale < 10**1024:
        raise ValueError("scale must be a positive integer of at most 1024 digits")
    delta = 1 - _number(confidence, "confidence")
    if not 0 < delta < 1:
        raise ValueError("confidence must be strictly between zero and one")
    if fixed_horizon is not None and (
        type(fixed_horizon) is not int or fixed_horizon < 2
    ):
        raise ValueError("fixed_horizon must be an integer of at least two")
    if selection not in ("best", "weighted", "optimize"):
        raise ValueError("selection must be 'best', 'weighted' or 'optimize'")
    if method == "product" and selection == "best":
        raise ValueError("method='product' requires selection='weighted' or 'optimize'")
    if selection == "optimize" and len(names) != 2:
        raise ValueError("Optimization requires exactly two models")
    if (selection == "weighted") != (weights is not None):
        raise ValueError("Supply weights exactly when selection='weighted'")
    if isinstance(weights, (str, bytes, set, frozenset, Mapping)):
        raise ValueError("Supply weights in the same order as model names")
    qs = None if weights is None else tuple(_number(w, "weight") for w in weights)
    if qs is not None and (len(qs) != len(names) or min(qs) < 0 or sum(qs) != 1):
        raise ValueError(
            "Supply one nonnegative weight per model summing to exactly one"
        )
    return _Protocol(names, scale, delta, selection, qs, fixed_horizon, method)


def _encode(
    y_true: Iterable[object], predictions: Mapping[str, Iterable[object]], p: _Protocol
) -> bytes:
    if isinstance(y_true, (str, bytes, set, frozenset, Mapping)) or any(
        isinstance(col, (str, bytes, set, frozenset, Mapping))
        for col in predictions.values()
    ):
        raise ValueError("Supply ordered, aligned columns of scalar values")
    rows = [",".join(("outcome", *p.models))]
    streams = [iter(y_true), *(iter(predictions[name]) for name in p.models)]
    if len({id(it) for it in streams}) != len(streams):
        raise ValueError(
            "Each column needs its own iterator. Materialize shared inputs first."
        )
    for y, *values in zip(*streams, strict=True):
        # A scalar NumPy boolean is neither bool nor numbers.Real.
        is_bool = isinstance(y, bool) or (
            getattr(y, "ndim", None) == 0
            and getattr(getattr(y, "dtype", None), "kind", None) == "b"
        )
        label = int(y) if is_bool else _number(y, "outcome")
        if label not in (0, 1):
            raise ValueError("Outcomes must be binary (zero or one)")
        fields = [str(label)]
        for name, value in zip(p.models, values, strict=True):
            q = _number(value, f"forecast in {name}")
            if not 0 <= q <= 1:
                raise ValueError(
                    f"Forecast in {name} outside [0, 1] at row {len(rows)}"
                )
            fields.append(str(round(q * p.scale)))
        rows.append(",".join(fields))
    if len(rows) < 3:
        raise ValueError("At least two prediction rows are required")
    return ("\n".join(rows) + "\n").encode("ascii")


@dataclass(frozen=True)
class Report:
    """Verified snapshot. Scores and endpoints are exact fractions on the recorded grid."""

    rows: int
    models: tuple[str, ...]
    selected_model: str | None
    weights: tuple[Fraction, ...] | None
    mean_brier: Fraction
    anytime_upper: Fraction
    fixed_upper: Fraction | None
    input_sha256: str
    applied_method: str
    component_bounds: tuple[tuple[str, Fraction], ...]
    _protocol: _Protocol = field(repr=False)
    _csv: bytes = field(repr=False)
    _json: bytes = field(repr=False)
    _proof: bytes | None = field(repr=False, compare=False)

    @property
    def method(self) -> Method:
        return self._protocol.method

    @property
    def confidence(self) -> Fraction:
        return 1 - self._protocol.delta

    @property
    def scale(self) -> int:
        return self._protocol.scale

    @property
    def selection(self) -> Selection:
        return self._protocol.selection

    @property
    def component_confidence(self) -> Fraction:
        return 1 - self._protocol.delta / len(self.component_bounds)

    def write_html(self, path: str | Path, *, title: str | None = None) -> Path:
        """Reverify the snapshot, then write a standalone summary without prediction rows."""
        from ._html import render

        self.verify()
        output = Path(path)
        html = render(self, title)
        with output.open("x", encoding="utf-8") as stream:
            stream.write(html)
        return output

    def verify(self) -> bool:
        """Recheck this in-memory snapshot. Use formalslt.verify for files on disk."""
        checked = _check(
            self._csv, self._json, self._protocol, self.input_sha256, self._proof
        )
        if self != checked:
            raise ValueError("Report fields differ from the checked receipt")
        return True

    def save(self, directory: str | Path) -> Path:
        """Write a new directory. predictions.csv contains the original evaluation rows."""
        folder = Path(directory)
        folder.mkdir(mode=0o700, parents=True, exist_ok=False)
        (folder / "predictions.csv").write_bytes(self._csv)
        if self._proof is not None:
            (folder / "CheckRisk.lean").write_bytes(self._proof)
        (folder / "certificate.json").write_bytes(self._json)
        return folder


def _check(
    raw: bytes,
    receipt: bytes,
    p: _Protocol,
    digest: str | None,
    proof: bytes | None,
) -> Report:
    cert = json.loads(receipt.decode("utf-8"), object_pairs_hook=checker.unique_object)
    cert, request, bounds = checker.checked(p.options(digest), raw, cert)
    applied = p.method
    if applied == "adaptive":
        applied = "quarter" if request["quarter"] else "stitched"
    return Report(
        rows=cert["rows"],
        applied_method=applied,
        component_bounds=tuple(bounds.items()),
        models=p.models,
        selected_model=cert.get("selected_model"),
        weights=tuple(map(Fraction, request["weights"])) or None,
        mean_brier=Fraction(request["observed"]),
        anytime_upper=Fraction(request["upper"]),
        fixed_upper=Fraction(request["fixed"])
        if request["fixed"] is not None
        else None,
        input_sha256=cert["input_sha256"],
        _protocol=p,
        _csv=raw,
        _json=receipt,
        _proof=proof,
    )


def certify(
    y_true: Iterable[object],
    predictions: Mapping[str, Iterable[object]],
    *,
    confidence: Number = 0.95,
    selection: Selection = "best",
    weights: Sequence[Number] | None = None,
    scale: int = 1_000_000,
    fixed_horizon: int | None = None,
    method: Method = "stitched",
) -> Report:
    """Select, blend or optimize and verify the result against the rounded rows in Lean.

    Use independent evaluation observations from one distribution. Fix the model
    catalog, confidence, procedure and optional fixed sample size before evaluation.
    Forecasts are rounded to the nearest integer on the scale, with ties to even.
    The product method applies only to supplied or optimized convex blends.
    """
    if not isinstance(predictions, Mapping):
        raise ValueError("predictions must map model names to probability columns")
    p = _protocol(
        tuple(predictions), scale, confidence, selection, weights, fixed_horizon, method
    )
    return _issue(_encode(y_true, predictions, p), p)


def certify_csv(
    csv: str | Path,
    *,
    models: Sequence[str],
    scale: int,
    confidence: Number = 0.95,
    selection: Selection = "best",
    weights: Sequence[Number] | None = None,
    fixed_horizon: int | None = None,
    method: Method = "stitched",
    expected_sha256: str | None = None,
) -> Report:
    """Certify an existing canonical integer forecast CSV without rewriting its bytes."""
    p = _protocol(models, scale, confidence, selection, weights, fixed_horizon, method)
    raw = Path(csv).read_bytes()
    if (
        expected_sha256 is not None
        and hashlib.sha256(raw).hexdigest() != expected_sha256
    ):
        raise ValueError("CSV differs from the external SHA-256 commitment")
    header = ",".join(("outcome", *p.models)).encode("ascii") + b"\n"
    if not raw.startswith(header) or not raw.endswith(b"\n") or b"\r" in raw:
        raise ValueError(
            "Use the exact outcome and model header, LF line endings and a final LF"
        )
    try:
        return _issue(raw, p)
    except CSVError as exc:
        raise ValueError(f"Invalid forecast CSV: {exc}") from exc


def _issue(raw: bytes, p: _Protocol) -> Report:
    import formalslt_iid_risk as issuer
    from formalslt_brier_tabular import canonical_json_bytes

    spec = issuer.Protocol(
        "outcome",
        p.models,
        p.delta / 2 if p.method == "adaptive" else p.delta,
        p.scale,
        p.fixed_horizon,
        p.weights,
        p.selection == "optimize",
    )
    proof = None
    if p.method in ("quarter", "product"):
        from ._quarter import analyze

        result = analyze(raw, spec, product=p.method == "product")
    else:
        result, source = issuer.analyze(raw, spec)
        proof = source.encode("utf-8")
        result["proof_sha256"] = hashlib.sha256(proof).hexdigest()
        if p.method == "adaptive":
            from ._quarter import analyze

            result = {
                "profile": "iid-brier-adaptive-v1",
                "stitched": result,
                "quarter": analyze(raw, spec),
            }
            proof = None
    return _check(
        raw,
        canonical_json_bytes(result),
        p,
        hashlib.sha256(raw).hexdigest(),
        proof,
    )


def verify(
    receipt: str | Path,
    *,
    models: Sequence[str],
    csv: str | Path | None = None,
    confidence: Number = 0.95,
    selection: Selection = "best",
    weights: Sequence[Number] | None = None,
    scale: int = 1_000_000,
    fixed_horizon: int | None = None,
    method: Method = "stitched",
    expected_sha256: str | None = None,
) -> Report:
    """Verify a saved report using the reviewer's protocol. Never load issuer code.

    Supply the original CSV or its independently retained SHA-256 for provenance.
    With neither, the result only applies to the bundled rows. CheckRisk.lean is ignored.
    """
    p = _protocol(models, scale, confidence, selection, weights, fixed_horizon, method)
    folder = Path(receipt)
    raw = (Path(csv) if csv is not None else folder / "predictions.csv").read_bytes()
    return _check(
        raw, (folder / "certificate.json").read_bytes(), p, expected_sha256, None
    )
