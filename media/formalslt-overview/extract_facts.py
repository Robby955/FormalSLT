#!/usr/bin/env python3
"""Extract overview-film facts from one exact FormalSLT commit.

Everything the film prints comes from here: the Lean statement on screen, the
axiom list, the library count, and the replay numbers.  All inputs are read
with ``git show`` at ``BOUND_SHA``, so the result does not depend on the
working tree.

``--series PATH`` also writes the curves the film draws.  That file is a
render input and is not tracked.
"""

from __future__ import annotations

import argparse
import csv
import io
import json
import math
import random
import re
import subprocess
import sys
import types
from pathlib import Path


BOUND_SHA = "c1f9fe5601e436e9dc18aadea670323912c594ce"
ROOT = Path(__file__).resolve().parents[2]
OUTPUT = Path(__file__).with_name("facts.json")

THEOREM_FILE = (
    "FormalSLT/PACBayes/GeneralObservationInfiniteEmpiricalBernsteinStitch.lean"
)
THEOREM_NAME = "exists_generalInfiniteEmpiricalBernstein_event"
THEOREM_QUALIFIED = (
    "FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch."
    + THEOREM_NAME
)
THEOREM_SHAPES = (
    r"\(mu\s*:\s*Measure\s+Z\)\s*\[IsProbabilityMeasure\s+mu\]",
    r"∃\s+E\s*:\s*Set\s*\(ℕ\s*→\s*Z\)",
    r"Measure\.infinitePi\s*\(fun\s+_\s*:\s*ℕ\s*↦\s*mu\)\s*E\s*≤\s*"
    r"ENNReal\.ofReal\s+delta",
    r"∀\s+x,\s*x\s*∉\s*E\s*→\s*∀\s+n\s*:\s*ℕ,\s*2\s*≤\s*n\s*→",
    r"∀\s+posterior\s*:\s*Measure\s+Θ",
    r"posterior\s*≪\s*prior",
    r"\(5\s*/\s*2\s*:\s*ℝ\)\s*\*\s*Real\.sqrt",
    r"continuousInfiniteEmpiricalBernsteinComplexity",
)

AXIOM_GATE = "scripts/check_axioms.sh"
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
COUNT_BADGE = "docs/badges/theorems.json"

BENCHMARK_FILE = "benchmark/general_observation_empirical_bernstein.py"
OCCUPANCY_FILE = (
    "applications/brier_monitor/generated/uci357-monitor-predictions-v1.csv"
)
SCENARIO = "occupancy_resampled"
FIXED_MODEL = "logistic_all_sensor"
HORIZON = 4096
DELTA = 0.05
STREAMS = 2000
SHOWN_STREAM = 1
SEED_FORMAT = "film-{index}"
# The textbook bound is first read here; before it the normal approximation
# is poor for these losses and would add misses unrelated to repeated looks.
FIRST_LOOK = 256
# One-sided 95% normal quantile.
Z95 = 1.6448536269514722


def git(*args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(ROOT), *args],
        check=True,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ).stdout


def source_at(file_name: str) -> str:
    return git("show", f"{BOUND_SHA}:{file_name}")


def require(pattern: str, source: str, description: str) -> re.Match[str]:
    match = re.search(pattern, source, flags=re.MULTILINE)
    if match is None:
        raise SystemExit(f"missing fact at {BOUND_SHA}: {description}")
    return match


def statement_for(file_name: str, declaration_name: str) -> str:
    """The declaration from ``theorem`` up to, not including, ``:= by``."""
    source = source_at(file_name)
    return require(
        rf"^(?P<statement>theorem\s+{re.escape(declaration_name)}\b[\s\S]*?)"
        rf"\s*:=\s*by",
        source,
        f"complete theorem statement {declaration_name}",
    ).group("statement")


def load_benchmark() -> types.ModuleType:
    """The replay benchmark and its data, both read at ``BOUND_SHA``."""
    name = "formalslt_overview_benchmark"
    module = types.ModuleType(name)
    module.__file__ = str(ROOT / BENCHMARK_FILE)
    sys.modules[name] = module
    exec(compile(source_at(BENCHMARK_FILE), BENCHMARK_FILE, "exec"), module.__dict__)
    table_text = source_at(OCCUPANCY_FILE)

    def occupancy_table() -> list[tuple[int, tuple[int, ...]]]:
        rows = []
        for record in csv.DictReader(io.StringIO(table_text, newline="")):
            outcome = int(record["outcome"])
            scaled = tuple(
                int(record[f"{model}_q"]) for model in module.OCCUPANCY_MODELS
            )
            if outcome not in (0, 1) or any(
                not 0 <= q <= module.OCCUPANCY_SCALE for q in scaled
            ):
                raise SystemExit("unexpected occupancy row at the bound commit")
            rows.append((outcome, scaled))
        if len(rows) != module.OCCUPANCY_ROWS:
            raise SystemExit("unexpected occupancy row count at the bound commit")
        return rows

    module._occupancy_table = occupancy_table
    return module


def replay(
    bench: types.ModuleType, index: int
) -> list[tuple[int, float | None, float, float]]:
    """One stream, at every ``n >= 2``.

    Each row is ``(n, textbook, bound, truth)``.  ``textbook`` is the
    fixed-sample 95% upper bound, by the normal approximation, for the error
    of ``FIXED_MODEL`` (``None`` before ``FIRST_LOOK``).  ``bound`` is the
    theorem's right-hand side for the model with the smaller observed error
    so far, and ``truth`` is that model's population error.
    """
    scenario = bench.occupancy_scenario()
    if scenario.name != SCENARIO:
        raise SystemExit("unexpected replay scenario at the bound commit")
    truth = scenario.population_risk
    prior = scenario.prior
    fixed = scenario.hypotheses.index(FIXED_MODEL)
    selection_cost = [
        bench.kl_divergence(
            [1.0 if j == k else 0.0 for j in range(len(prior))], prior
        )
        for k in range(len(prior))
    ]
    rng = random.Random(SEED_FORMAT.format(index=index))
    totals = [0.0] * len(prior)
    totals_sq = [0.0] * len(prior)
    rows = []
    for n in range(1, HORIZON + 1):
        losses = scenario.losses(scenario.draw(rng))
        for k, value in enumerate(losses):
            totals[k] += value
            totals_sq[k] += value * value
        if n < 2:
            continue
        rhat = [total / n for total in totals]
        best = min(range(len(prior)), key=lambda k: (rhat[k], k))
        bound = bench.bound(
            n,
            rhat[best],
            bench.bessel_variance(totals[best], totals_sq[best], n),
            selection_cost[best],
            DELTA,
        )
        fixed_bound = None
        if n >= FIRST_LOOK:
            variance = bench.bessel_variance(totals[fixed], totals_sq[fixed], n)
            fixed_bound = rhat[fixed] + Z95 * math.sqrt(variance / n)
        rows.append((n, fixed_bound, bound, truth[best]))
    return rows


def fixed_truth(bench: types.ModuleType) -> float:
    scenario = bench.occupancy_scenario()
    return scenario.population_risk[scenario.hypotheses.index(FIXED_MODEL)]


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--series",
        type=Path,
        help="also write the curves the film draws to this untracked file",
    )
    return parser.parse_args()


def main() -> None:
    args = parse_args()
    resolved = git("rev-parse", BOUND_SHA).strip()
    if resolved != BOUND_SHA:
        raise SystemExit(f"commit did not resolve exactly: {resolved}")

    statement = statement_for(THEOREM_FILE, THEOREM_NAME)
    for index, shape in enumerate(THEOREM_SHAPES, 1):
        require(shape, statement, f"statement shape {THEOREM_NAME} [{index}]")

    gate = source_at(AXIOM_GATE)
    require(re.escape(f'"{THEOREM_QUALIFIED}"'), gate, "theorem in the axiom gate")
    require(
        r'^ALLOWED=\("propext" "Classical\.choice" "Quot\.sound"\)$',
        gate,
        "allowed axioms of the gate",
    )

    count = json.loads(source_at(COUNT_BADGE))["message"]
    if not re.fullmatch(r"[0-9]{1,3}(,[0-9]{3})*", count):
        raise SystemExit(f"unexpected theorem count at {BOUND_SHA}: {count}")

    bench = load_benchmark()
    model_truth = fixed_truth(bench)
    looks = range(FIRST_LOOK, HORIZON + 1)
    # Streams whose textbook bound is below the truth at n, and streams where
    # that has happened at some look up to n.
    wrong_at = dict.fromkeys(looks, 0)
    first_wrong = dict.fromkeys(looks, 0)
    bound_misses = 0
    shown = None
    for index in range(1, STREAMS + 1):
        rows = replay(bench, index)
        seen = False
        for n, textbook, _bound, _truth in rows:
            if textbook is not None and textbook < model_truth:
                wrong_at[n] += 1
                if not seen:
                    first_wrong[n] += 1
                    seen = True
        if any(bound <= truth for _n, _f, bound, truth in rows):
            bound_misses += 1
        if index == SHOWN_STREAM:
            shown = rows
    assert shown is not None
    wrong_so_far = {}
    running = 0
    for n in looks:
        running += first_wrong[n]
        wrong_so_far[n] = running
    last_n, _last_textbook, last_bound, last_truth = shown[-1]
    assert last_n == HORIZON

    def percent(streams: int) -> str:
        """Whole percent of the streams, halves rounded up, in integers."""
        return str((200 * streams + STREAMS) // (2 * STREAMS))

    facts = {
        "schema": "formalslt-overview-v4",
        "commit": BOUND_SHA,
        "short_commit": BOUND_SHA[:7],
        "theorem": {
            "file": THEOREM_FILE,
            "name": THEOREM_NAME,
            "qualified_name": THEOREM_QUALIFIED,
            "statement": statement.splitlines(),
        },
        "axioms": list(AXIOMS),
        "library": {"theorems_and_lemmas": count},
        "replay": {
            "benchmark": BENCHMARK_FILE,
            "data": OCCUPANCY_FILE,
            "scenario": SCENARIO,
            "horizon": f"{HORIZON:,}",
            "delta": "0.05",
            "streams": f"{STREAMS:,}",
            "seed_format": SEED_FORMAT,
            "shown_stream": SHOWN_STREAM,
            "textbook_bound": {
                "model": FIXED_MODEL,
                "confidence": "95%",
                "first_look": FIRST_LOOK,
                "streams_wrong_at_horizon": f"{wrong_at[HORIZON]:,}",
                "percent_wrong_at_horizon": percent(wrong_at[HORIZON]),
                "streams_wrong_at_some_look": f"{wrong_so_far[HORIZON]:,}",
                "percent_wrong_at_some_look": percent(wrong_so_far[HORIZON]),
            },
            "theorem_bound": {
                "rule": "smaller observed error so far",
                "first_look": 2,
                "streams_wrong_at_some_look": f"{bound_misses:,}",
                "shown_final": f"{last_bound:.3f}",
                "shown_final_truth": f"{last_truth:.3f}",
            },
        },
    }
    OUTPUT.write_text(
        json.dumps(facts, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    print(f"wrote {OUTPUT.relative_to(ROOT)} from {BOUND_SHA}")

    if args.series is not None:
        series = {
            "commit": BOUND_SHA,
            "streams": STREAMS,
            "looks": [
                [n, wrong_at[n] / STREAMS, wrong_so_far[n] / STREAMS] for n in looks
            ],
            "shown": [[n, bound, truth] for n, _f, bound, truth in shown],
        }
        args.series.parent.mkdir(parents=True, exist_ok=True)
        args.series.write_text(json.dumps(series) + "\n", encoding="utf-8")
        print(f"wrote {args.series}")


if __name__ == "__main__":
    main()
