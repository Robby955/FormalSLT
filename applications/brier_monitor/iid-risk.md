# Certify expected Brier loss from iid predictions

Use held-out binary outcomes and probability predictions from a fixed catalog of
models. FormalSLT selects the column with the lowest mean squared error (ties
go to the first listed column) and certifies an upper bound on that model's
expected squared error on a fresh observation from the same distribution.

## Run it on a CSV

Build the checker once from the repository root.

```sh
lake exe cache get
lake build FormalSLT.Applications.IidBrierRiskCertificate
```

For a CSV with columns `outcome,baseline,model`, use these commands. Outcomes
are 0 or 1. Forecasts can be decimals or fractions between 0 and 1. For integer
numerators, pass the common denominator with `--scale`. Other columns are ignored.

```sh
bin/formalslt iid-risk predictions.csv --models baseline model --out receipt
bin/formalslt verify-iid-risk predictions.csv --models baseline model --receipt receipt
```

The default failure probability is 1/20. Set it with `--delta` before
evaluation. If you also planned a fixed sample size, pass the same
`--fixed-horizon N` to both commands. The CSV must contain exactly N data
rows. Record that choice before looking at outcomes. For ongoing monitoring,
rerun the anytime certificate on successive prefixes with the same model
catalog, confidence level, and row order.

The output directory contains `certificate.json` (exact rational endpoints,
selected column, protocol, and SHA-256 of the input) and `CheckRisk.lean` (the
histogram, arithmetic proofs, and statistical theorems). Verification rebuilds
both from the supplied CSV and options, compares the bytes, and runs Lean.
The unrounded bounds can exceed 1 on small samples. In that case the known
Brier range already gives a tighter upper bound of 1.

## What the certificate assumes

The rows, each containing the outcome and **all** forecasts together, must be
independent draws from one distribution. Fix the forecast rules and the list of
candidate columns before examining evaluation outcomes. The forecasts within
a row can be dependent. The time-uniform empirical-Bernstein theorem covers all
prefix lengths from two onward and every candidate, so both the reporting time
and the selected model may depend on earlier results.

Lean checks the count and first two Brier-loss moments of the selected model's
encoded histogram, the rational upper endpoint, and the theorem connecting it
to expected risk on iid paths with those observed losses. The CSV parser and
replay bind the histogram to the file. Data collection, iid sampling, and
prediction timing are assumptions supplied by the user.

The optional fixed-sample comparator uses a two-sided Hoeffding bound and a
union bound over the declared models. Both methods use the same selected model,
sample, and failure probability. Each endpoint has its own coverage guarantee.
Choosing the smaller endpoint after inspection requires a separate joint
error budget.

## Reproduce the occupancy benchmark

```sh
python3 benchmark/occupancy_iid_certificate.py --out occupancy-run
bin/formalslt verify-iid-risk occupancy-run/predictions.csv \
  --models constant_train_prevalence logistic_all_sensor --scale 65535 \
  --fixed-horizon 4096 --receipt occupancy-run/receipt
```

The [published receipt](generated/occupancy-iid-risk-v1/certificate.json) and its
[standalone Lean proof](generated/occupancy-iid-risk-v1/CheckRisk.lean) are
reproduced byte for byte in the test suite.

The benchmark draws 4,096 rows with replacement from the 8,224 tracked UCI
occupancy forecasts. It uses replicate zero of the existing empirical-Bernstein
benchmark, seed 20261202, and a prespecified horizon of 4,096. Of the two
models, the sensor logistic model has the lower sample loss.

The observed mean Brier loss was **0.060247**. The mean over the entire
8,224-row sampling population is **0.061198** (rounded). At 95% confidence,
the fixed-horizon Hoeffding upper bound was **0.083555** and the anytime
empirical-Bernstein upper bound was **0.096132**.

The fixed-sample bound is tighter on this draw. The anytime bound also permits
repeated inspection and data-dependent stopping. This replay evaluates risk
under the empirical resampling law. For the original chronological deployment
stream, see the [occupancy monitoring replay](README.md#replay-the-occupancy-certificate).
