"""Quarter-tilt and product-posterior issuers. Lean rechecks the CSV."""

from fractions import Fraction
from itertools import combinations_with_replacement

from formalslt_brier_tabular import ceil_to_grid, sha256_bytes
from formalslt_ensemble import best_blend
from formalslt_iid_risk import GRID, LogWitness, Protocol, prediction_rows, sqrt_up


def _log(x: Fraction) -> Fraction:
    """Rational ceiling from SharpLog.logBound, used only with x >= 1."""
    w = LogWitness.for_ratio(x)
    y = (w.residual - 1) / (w.residual + 1)
    partial = sum((y**i / i for i in range(1, 16, 2)), start=Fraction())
    series = 2 * (partial + y**17 / (1 - y * y))
    return w.exponent * Fraction(6931471808, 10**10) + min(w.residual - 1, series)


def analyze(raw: bytes, spec: Protocol, *, product: bool = False) -> dict[str, object]:
    """Accumulate first and second moments of scaled errors in a single pass."""
    if spec.scale is None:
        raise ValueError("The quarter-tilt checker needs a common scale")
    scale = spec.scale
    k = len(spec.models)
    blend = spec.weights is not None or spec.optimize
    if product and not blend:
        raise ValueError("The product method requires blend weights or optimization")
    catalog = k * k if blend else k
    pairs = (
        list(combinations_with_replacement(range(k), 2))
        if blend
        else [(i, i) for i in range(k)]
    )
    first = dict.fromkeys(pairs, 0)
    second = dict.fromkeys(pairs, 0)
    n = 0
    for y, qs in prediction_rows(raw, spec):
        n += 1
        errors = [int(q * scale) - y * scale for q in qs]
        for i, j in pairs:
            loss = errors[i] * errors[j]
            first[i, j] += loss
            second[i, j] += loss**2
    complexity = _log(Fraction(catalog))
    coefficient = Fraction(1, 6)
    if product:
        # A single KL ceiling for all product posteriors w ⊗ w. Keep the
        # original ordered-pair count for the separate fixed-horizon check.
        complexity = min(_log(Fraction(k * (k + 15), 16)), complexity)
        coefficient = 4 * _log(Fraction(4, 3)) - 1
    overhead = 4 * (complexity + _log(1 / spec.delta)) / n
    correction = (2 + _log(Fraction(n))) / (4 * n)
    means = {ij: Fraction(first[ij], n * scale**2) for ij in pairs}
    variances = {
        ij: (Fraction(second[ij], scale**4) - n * means[ij] ** 2) / (n - 1)
        for ij in pairs
    }
    upper = {
        ij: ceil_to_grid(
            means[ij] + overhead + coefficient * (variances[ij] + correction), GRID
        )
        for ij in pairs
    }
    protocol = spec.encode()
    result: dict[str, object] = dict(
        rows=n, input_sha256=sha256_bytes(raw), protocol=protocol
    )
    if not blend:
        i = min(range(k), key=lambda j: means[j, j])
        mean = means[i, i]
        cap = upper[i, i]
        result.update(
            profile="iid-selected-brier-quarter-v1",
            selected_index=i,
            selected_model=spec.models[i],
            bessel_variance=str(variances[i, i]),
        )
    else:
        weights = spec.weights
        if spec.optimize:
            weights = best_blend(upper[0, 0], upper[0, 1], upper[1, 1])
        if weights is None:
            raise ValueError("Missing blend weights")
        mass = {
            (i, j): weights[i] * weights[j] * (1 if i == j else 2) for i, j in pairs
        }
        mean = sum((mass[ij] * means[ij] for ij in pairs), start=Fraction())
        cap = ceil_to_grid(
            sum((mass[ij] * upper[ij] for ij in pairs), start=Fraction()), GRID
        )
        protocol.update(
            weighting="minimize-anytime-upper" if spec.optimize else "supplied",
            weights=list(map(str, weights)),
        )
        result.update(
            profile="iid-ensemble-brier-product-v1"
            if product
            else "iid-ensemble-brier-quarter-v1",
            model_mean_brier={m: str(means[i, i]) for i, m in enumerate(spec.models)},
            model_anytime_upper={
                m: str(upper[i, i]) for i, m in enumerate(spec.models)
            },
        )
    result.update(mean_brier=str(mean), anytime_upper=str(cap))
    if spec.fixed_horizon is not None:
        radius = sqrt_up(LogWitness.for_ratio(2 * catalog / spec.delta).upper / (2 * n))
        result["fixed_hoeffding_upper"] = str(ceil_to_grid(mean + radius, GRID))
    return result
