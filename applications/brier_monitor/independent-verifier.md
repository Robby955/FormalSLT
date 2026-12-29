# Check an iid Brier report from the original rows

A reviewer can check the numerical claims in a saved `certificate.json` without
running the issuing program or loading its `CheckRisk.lean`. The reviewer supplies
the CSV and the intended protocol. A fixed Lean program reads those rows, computes
the losses and confidence bounds with exact arithmetic, and rejects any discrepancy.

The [Python package](../../python/README.md) invokes this verifier automatically on issuance.
Its installed command is `formalslt-verify`. From a checkout, use `bin/formalslt verify-rows`.
Match the procedure and model order to the independently recorded protocol.
The default `--method stitched` also accepts original v0.5.0 receipts.
Use `--method quarter` for fixed quarter tilt, `--method product` for a
product-posterior blend or `--method adaptive` to check both components of
a split-budget report. The adaptive choice covers stitched and quarter.
Product requires `--weights` or `--optimize-weights`.

## Try the Spambase report

Run from the repository root with the project's Lean toolchain, mathlib and Python 3.

```sh
lake exe cache get
lake build FormalSLT.Applications.ProductBrier FormalSLT.Applications.VerifiedBrierFixed
python3 scripts/verify_brier_rows.py benchmark/output/spambase-ensemble-v1.csv \
  --receipt applications/brier_monitor/generated/spambase-ensemble-v1 \
  --models words typography --scale 10000 --delta 1/20 \
  --optimize-weights --fixed-horizon 2398 \
  --expected-sha256 757e108a2ddab42d80e616341e686e5cb1eb9fe4fd4f0b71c4c18f07c3514a29
```

This checks the 2,398 rows, weights `72553/112706` and `40153/112706`,
the two individual models and the blend. The blend's anytime upper bound is
`139277/1000000`. The separate fixed-horizon upper bound is `115111/1000000`.
An exit code of 0 with `VERIFIED` means acceptance. Code 1 indicates a rejected
report or malformed data. Code 2 indicates usage, file or execution failure.

## Check another report

- Supply the [issuer's receipt directory](iid-risk.md), your original CSV and a
  protocol obtained independently. Use `--outcome` for a label other than `outcome`.
- The first line must be the outcome and exactly the requested model names, in
  order. Use distinct ASCII letters, digits, underscores or hyphens for names.
  Every line ends in LF, including the last. Supply at least two rows with
  0/1 outcomes and integer numerators from 0 through `--scale`. Use canonical
  digits without padding, extra columns, quotes, spaces or a byte order mark.
  The checker supports scales and numerators up to 1,024 digits. This format
  covers a subset of inputs accepted by the issuer.
- Give `--delta` and each weight as a reduced nonnegative fraction or integer.
  Delta defaults to `1/20` and must lie strictly between zero and one.
  Without a weighting flag the first model attaining the smallest empirical
  loss wins. Use `--weights 1/2 1/2` for an equal blend, or `--optimize-weights`
  to check a two-model minimum. The objective is the weighted sum of ordered
  pair bounds before final rounding. Optimality concerns that objective alone.
- Include `--fixed-horizon` exactly when the receipt claims a fixed comparison.
  For that statistical guarantee the sample size must have been fixed in advance.
- Pin `--expected-sha256` to an independently retained digest when the original
  file identity matters. An issuer can replace both the file and its own digest.
  A permutation of whole rows can preserve every aggregate.

## What acceptance establishes

The [decoder](../../FormalSLT/Applications/VerifiedBrierInput.lean) checks the
canonical CSV round trip. The [alignment proof](../../FormalSLT/Applications/VerifiedBrierRows.lean)
derives both column and paired losses from each single row. The
[endpoint calculation](../../FormalSLT/Applications/VerifiedBrierEndpoint.lean)
bounds logs and square roots and rounds up on the millionth grid.
[Selection and blending](../../FormalSLT/Applications/VerifiedBrierRisk.lean)
check the observed Brier score, upper bound and applicable weight conditions.

In [the text-level theorems](../../FormalSLT/Applications/VerifiedBrierChecker.lean),
`selected_text_sound` and `blend_text_sound` each give an exceptional event of
probability at most δ under a fixed iid row law. Outside that event every accepted
report on every genuine prefix for that procedure bounds expected loss on a fresh
row from that law. For blends this includes data-chosen weights. The
[fixed-horizon theorems](../../FormalSLT/Applications/VerifiedBrierFixed.lean)
apply separately. Choosing the best among different procedures or horizons after
seeing results needs its own error control.

The Lean kernel checks the general implications. Each command evaluates the
checker using the Lean runtime. The trusted boundary includes file handling,
SHA-256, JSON conversion, command-line protocol binding, runtime execution and
output rendering. Stitched receipts carry an issuer `proof_sha256` checked for format only.
Quarter-tilt reports use a fixed verifier without generated proof metadata. Their
[CSV-level theorems](../../FormalSLT/Applications/QuarterBrier.lean) use a single
event per procedure over all accepted reports. The
[finite-catalog bound](../../FormalSLT/PACBayes/FiniteQuarterTilt.lean) and
[logarithm ceiling](../../FormalSLT/Applications/SharpLog.lean) are checked separately.
The [product proof](../../FormalSLT/Applications/ProductBrier.lean) covers
the pooled blend bound. The [adaptive proof](../../FormalSLT/Applications/AdaptiveBrier.lean)
splits the error budget equally. Both constituent claims must pass before
the lower endpoint can be selected.
Use `verify-iid-risk` for byte-for-byte reconstruction of original stitched artifacts.
No CSV check establishes iid sampling, chronology, authenticity or the timing of
forecasts and protocol choices.

## Reproduce the checks

```sh
lake env lean examples/CheckVerifiedBrierRisk.lean
python3 -m pytest -q tests/test_verified_brier_rows.py
python3 benchmark/brier_verifier_fault.py --out applications/brier_monitor/local/row-faults
```

The benchmark requires a new output directory. It injects a one-row shift of
the second forecast in memory on two synthetic 512-row inputs. It runs the
original issuer and replay with and without the defect, then checks each receipt
against the untouched CSV in a separate process. The correct replay already
rejects the faulty issuer. When replay shares the defect, both agree on an
incorrect report. The independent checker rejects it.

| Profile | Correct mean | Injected mean | Correct anytime upper | Injected anytime upper |
| --- | ---: | ---: | ---: | ---: |
| Selected model | 0.5 | 0 | 0.783525 | 0.103503 |
| Equal blend | 0.5 | 0.25 | 0.796211 | 0.453275 |

Both faults change a decision at an upper bound below 0.5. The selected model
switches to a column that is wrong on every original row. In the blend, both
individual scores stay the same. These are deliberate fault injections.
They give no estimate of real defect rates or statistical coverage.
