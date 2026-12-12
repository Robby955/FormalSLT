"""Regression checks for the held-out UCI email forecasts."""

import csv
import hashlib
import io
import zipfile
from fractions import Fraction

import pytest

from benchmark import spambase_ensemble as spam


def test_training_uses_only_the_training_labels():
    def email(first_feature: int, label: int) -> str:
        return ",".join([str(first_feature), *(["0"] * 56), str(label)]) + "\n"

    # All four rows have the same two model buckets. Only the first two train.
    train = email(1, 1) + email(1, 1)
    for label in (0, 1):
        data = train + email(2, label) + email(2, label)
        actual = spam.predict(data.encode("ascii")).decode("ascii")
        assert actual == "outcome,words,typography\n" + f"{label},7500,7500\n" * 2


def test_source_mismatch_stops_the_refit(tmp_path):
    archive = tmp_path / "spambase.zip"
    with zipfile.ZipFile(archive, "w") as source:
        source.writestr("spambase.data", b"changed")
    with pytest.raises(ValueError, match="differs"):
        spam.regenerate(archive)


def test_held_out_scores():
    raw = spam.PREDICTIONS.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == spam.PREDICTION_SHA256
    rows = list(csv.DictReader(io.StringIO(raw.decode("ascii"))))
    assert len(rows) == spam.HORIZON == 2398
    assert sum(int(r["outcome"]) for r in rows) == 946
    totals = [Fraction(0), Fraction(0), Fraction(0)]
    for row in rows:
        y = int(row["outcome"])
        words = Fraction(int(row["words"]), spam.SCALE)
        typography = Fraction(int(row["typography"]), spam.SCALE)
        for i, p in enumerate((words, typography, (words + typography) / 2)):
            totals[i] += (p - y) ** 2
    assert [s / len(rows) for s in totals] == [
        Fraction(22067979449, 239800000000),
        Fraction(29302296983, 239800000000),
        Fraction(8137475297, 95920000000),
    ]
