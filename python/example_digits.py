"""Reproduce an iid workflow with scikit-learn 1.9.0 on its local digits data."""

import argparse
from pathlib import Path

from sklearn.datasets import load_digits
from sklearn.ensemble import RandomForestClassifier
from sklearn.linear_model import LogisticRegression
from sklearn.model_selection import train_test_split

import formalslt

SEED = 20261227


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "directory", type=Path, help="New directory for rows and certificate"
    )
    args = parser.parse_args()
    x, y = load_digits(return_X_y=True)
    train, test, labels, truth = train_test_split(
        x / 16.0, y % 2 == 1, train_size=600, random_state=SEED
    )
    predictors = {
        "logistic": LogisticRegression(max_iter=1000, random_state=SEED),
        "forest": RandomForestClassifier(n_estimators=100, random_state=SEED, n_jobs=1),
    }
    probabilities = {
        name: m.fit(train, labels).predict_proba(test)[:, 1]
        for name, m in predictors.items()
    }
    result = formalslt.certify(
        truth, probabilities, selection="optimize", method="quarter", scale=10000
    )
    print(f"{result.rows} predictions, weights {result.weights}")
    print(
        f"Brier loss {float(result.mean_brier):.6f}, anytime upper {float(result.anytime_upper):.6f}"
    )
    result.save(args.directory)
    reviewed = formalslt.verify(
        args.directory,
        models=["logistic", "forest"],
        selection="optimize",
        method="quarter",
        scale=10000,
        expected_sha256=result.input_sha256,
    )
    print(f"Verified {reviewed.input_sha256}")
    print(
        "Retrospective integration check. The split cannot establish independent writers."
    )


if __name__ == "__main__":
    main()
