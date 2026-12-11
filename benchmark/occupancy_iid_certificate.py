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
    REPO_ROOT, _occupancy_table, occupancy_population_risk_exact,
)


def replay(out: Path) -> None:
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
        subprocess.run([str(cli), "iid-risk", *args, "--out", str(receipt)], check=True)
        result = json.loads((receipt / "certificate.json").read_text())
        truth = occupancy_population_risk_exact()[result["selected_index"]]
        print(f"Source {OCCUPANCY_CSV.name}, {len(table)} rows, replicate 0, seed {DEFAULT_SEED}.")
        print(f"{result['selected_model']} observed Brier {float(Fraction(result['mean_brier'])):.6f}; "
              f"empirical-law expected Brier {float(truth):.6f} ({truth}).")
        bundle.rename(out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path)
    replay(parser.parse_args().out)
