"""Issue and independently review a bound, then reject a one-unit understatement."""

import json
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import formalslt


def main() -> None:
    csv = Path(__file__).resolve().parents[1] / "benchmark/output/spambase-ensemble-v1.csv"
    protocol = dict(
        models=["words", "typography"],
        scale=10_000,
        confidence=0.95,
        selection="optimize",
        method="product",
    )
    report = formalslt.certify_csv(csv, **protocol)
    with TemporaryDirectory() as temp:
        bundle = report.save(Path(temp) / "review")
        checked = formalslt.verify(bundle, csv=csv, **protocol)
        if checked != report or checked.anytime_upper != Fraction(93642, 1_000_000):
            raise AssertionError("Unexpected Spambase receipt")
        print(f"{checked.rows} rows, verified upper bound {float(checked.anytime_upper):.6f}")

        # Keep the forecasts, input digest and weights intact. Change only the claim.
        path = bundle / "certificate.json"
        receipt = json.loads(path.read_bytes())
        receipt["anytime_upper"] = str(checked.anytime_upper - Fraction(1, 1_000_000))
        path.write_text(json.dumps(receipt), encoding="ascii")
        try:
            formalslt.verify(bundle, csv=csv, **protocol)
        except ValueError as exc:
            if "REJECTED" not in str(exc):
                raise
            print("Rejected the altered upper bound 0.093641")
        else:
            raise AssertionError("The checker accepted an understated bound")


if __name__ == "__main__":
    main()
