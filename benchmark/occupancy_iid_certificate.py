#!/usr/bin/env python3
"""Replay the first seeded occupancy replicate and check both risk endpoints in Lean."""

import argparse
import csv
import json
import random
import subprocess
import tempfile
from fractions import Fraction
from pathlib import Path

from general_observation_empirical_bernstein import (
    DEFAULT_HORIZON, DEFAULT_SEED, OCCUPANCY_CSV, OCCUPANCY_MODELS, OCCUPANCY_SCALE,
    REPO_ROOT, _occupancy_table,
)


def replay(out: Path, optimize: bool = False) -> None:
    if out.exists():
        raise ValueError(f"output already exists: {out}")
    out.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        bundle = Path(tmp) / "occupancy"
        bundle.mkdir()
        table = _occupancy_table()
        rng = random.Random(f"{DEFAULT_SEED}:occupancy_resampled:0")
        stream = bundle / "predictions.csv"
        with stream.open("w", newline="", encoding="utf-8") as dest:
            writer = csv.writer(dest, lineterminator="\n")
            writer.writerow(("outcome", *OCCUPANCY_MODELS))
            for _ in range(DEFAULT_HORIZON):
                outcome, qs = table[rng.randrange(len(table))]
                writer.writerow((outcome, *qs))
        cli = REPO_ROOT / "bin" / "formalslt"
        receipt = bundle / "receipt"
        args = [str(stream), "--models", *OCCUPANCY_MODELS, "--scale", str(OCCUPANCY_SCALE),
                "--fixed-horizon", str(DEFAULT_HORIZON), "--delta", "1/20"]
        if optimize:
            args.append("--optimize-weights")
        subprocess.run([str(cli), "iid-risk", *args, "--out", str(receipt)], check=True)
        result = json.loads((receipt / "certificate.json").read_text())
        if optimize:
            weights = tuple(map(Fraction, result["protocol"]["weights"]))
            label = "Blended forecast"
        else:
            weights = tuple(int(i == result["selected_index"]) for i in range(len(OCCUPANCY_MODELS)))
            label = result["selected_model"]
        truth = sum((sum(w * Fraction(q, OCCUPANCY_SCALE) for w, q in zip(weights, qs)) - y) ** 2
                    for y, qs in table) / len(table)
        print(f"Source {OCCUPANCY_CSV.name}, {len(table)} rows, replicate 0, seed {DEFAULT_SEED}.")
        print(f"{label} observed Brier {float(Fraction(result['mean_brier'])):.6f}; "
              f"empirical-law expected Brier {float(truth):.6f} ({truth}).")
        if out.exists():
            raise ValueError(f"output already exists: {out}")
        bundle.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--optimize-weights", action="store_true")
    args = parser.parse_args()
    replay(args.out, args.optimize_weights)
