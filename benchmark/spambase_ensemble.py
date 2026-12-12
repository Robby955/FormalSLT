#!/usr/bin/env python3
"""Replay a pair of held-out UCI Spambase forecasts with equal ensemble weights."""

from __future__ import annotations

import argparse
import csv
import hashlib
import io
import subprocess
import tempfile
import zipfile
from collections import defaultdict
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PREDICTIONS = ROOT / "benchmark/output/spambase-ensemble-v1.csv"
SOURCE_SHA256 = "b1ef93de71f97714d3d7d4f58fc9f718da7bbc8ac8a150eff2778616a8097b12"
PREDICTION_SHA256 = "757e108a2ddab42d80e616341e686e5cb1eb9fe4fd4f0b71c4c18f07c3514a29"
SCALE = 10_000
HORIZON = 2398
Bucket = tuple[bool, ...]


def features(values: tuple[Fraction, ...]) -> tuple[Bucket, Bucket]:
    # Column order follows UCI's spambase.names, using zero-based indices.
    words = tuple(values[i] > 0 for i in (6, 15, 22, 23, 24, 26))
    typography = (values[51] > 0, values[52] > 0, values[55] >= 10,
                  values[54] >= 3, values[56] >= 100)
    return words, typography


def held_out(values: tuple[Fraction, ...]) -> bool:
    """Keep all copies of the same feature vector on one side of the split."""
    key = ",".join(map(str, values)).encode("ascii")
    return hashlib.sha256(key).digest()[0] < 128


def predict(raw: bytes) -> bytes:
    """Fit separate Laplace-smoothed frequency tables using only the training split."""
    tables = [defaultdict(lambda: [1, 1]) for _ in range(2)]
    test = []
    for index, row in enumerate(csv.reader(io.StringIO(raw.decode("ascii")))):
        values = tuple(map(Fraction, row[:-1]))
        label = int(row[-1])
        buckets = features(values)
        if held_out(values):
            # The original archive is sorted by label. Use a separate ordering key.
            order = hashlib.sha256(f"spambase-v1:{index}".encode("ascii")).digest()
            test.append((order, label, buckets))
        else:
            for table, bucket in zip(tables, buckets):
                table[bucket][label] += 1

    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(("outcome", "words", "typography"))
    for _, label, buckets in sorted(test):
        forecasts = []
        for table, bucket in zip(tables, buckets):
            ham, spam = table[bucket]
            forecasts.append(round(Fraction(spam * SCALE, ham + spam)))
        writer.writerow((label, *forecasts))
    return stream.getvalue().encode("ascii")


def regenerate(archive: Path) -> bytes:
    with zipfile.ZipFile(archive) as source:
        raw = source.read("spambase.data")
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("spambase.data differs from the published UCI file")
    return predict(raw)


def replay(out: Path, archive: Path | None = None) -> None:
    predictions = PREDICTIONS.read_bytes()
    if hashlib.sha256(predictions).hexdigest() != PREDICTION_SHA256:
        raise ValueError("the tracked Spambase forecast file has changed")
    if archive is not None and regenerate(archive) != predictions:
        raise ValueError("regenerated Spambase forecasts differ from the tracked CSV")
    with tempfile.TemporaryDirectory() as tmp:
        stream = Path(tmp) / PREDICTIONS.name
        stream.write_bytes(predictions)
        subprocess.run([
            str(ROOT / "bin/formalslt"), "iid-risk", str(stream),
            "--models", "words", "typography", "--weights", "1/2", "1/2",
            "--scale", str(SCALE), "--fixed-horizon", str(HORIZON),
            "--delta", "1/20", "--out", str(out),
        ], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", required=True, type=Path, help="new certificate directory")
    parser.add_argument("--archive", type=Path, help="also refit the models from UCI spambase.zip")
    args = parser.parse_args()
    replay(args.out, args.archive)
