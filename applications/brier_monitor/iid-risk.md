# Certify expected Brier loss from iid predictions

Use held-out binary outcomes and probability predictions from a fixed catalog of
models. FormalSLT bounds expected squared error on a fresh observation from
the same distribution. It can check a single model, select the best observed
model, or certify a weighted average of forecast probabilities.

For integer forecasts, the [independent Lean verifier](independent-verifier.md)
can also check the numbers directly from the original rows, even if the
issuer's generated proof is unavailable.

## Run it on a CSV

Build the checker once from the repository root.

```sh
lake exe cache get
lake build FormalSLT.Applications.EnsembleBrierRisk
```

For a CSV with columns `outcome,baseline,model`, use these commands. Outcomes
are 0 or 1. Forecasts can be decimals or fractions between 0 and 1. For integer
numerators, pass the common denominator with `--scale`. Other columns are ignored.
With no weighting option the tool selects the column with the lowest mean
squared error and breaks ties in column order.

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
model or weights, protocol, and SHA-256 of the input) and `CheckRisk.lean` (the
histogram, arithmetic proofs, and statistical theorems). Verification rebuilds
both from the supplied CSV and options, compares the bytes, and runs Lean.
The unrounded bounds can exceed 1 on small samples. In that case the known
Brier range already gives a tighter upper bound of 1.

## Certify a weighted forecast

Supply one nonnegative weight per model in column order. Weights must sum
exactly to one. Use fractions for values such as `1/3`. The forecast here is
one quarter of the baseline probability plus three quarters of the model
probability. The Brier score squares the difference between that blend and
the outcome.

```sh
bin/formalslt iid-risk predictions.csv --models baseline model \
  --weights 1/4 3/4 --out blend
bin/formalslt verify-iid-risk predictions.csv --models baseline model \
  --weights 1/4 3/4 --receipt blend
```

For exactly two models, `--optimize-weights` finds the blend with the lowest
anytime upper bound. It allows either model to receive zero weight. The
generated Lean theorem `Receipt.optimal` checks the minimum over all real
convex weights for the computed pair bounds. The minimizer of true population
risk is unknown.

```sh
bin/formalslt iid-risk predictions.csv --models baseline model \
  --optimize-weights --out optimized
bin/formalslt verify-iid-risk predictions.csv --models baseline model \
  --optimize-weights --receipt optimized
```

The receipt records exact weights, the blended model's observed loss and
bounds, and a breakdown by model. The component bounds use the same confidence
budget over model pairs, so you can compare them with the blend. Keep the same
weighting option when verifying a receipt.

### Why weights can depend on the data

For a row with binary label `y`, each error `eᵢ = pᵢ − y` has the same sign.
Every product `eᵢ eⱼ` lies in [0,1]. The blended loss is exactly
`∑ᵢ ∑ⱼ wᵢ wⱼ eᵢ eⱼ`. The checker computes those products within rows before
grouping equal values. A single event covers all K² ordered pairs for a fixed
catalog of K models. Weighting their upper bounds therefore covers every
convex blend, including one chosen from the observed data.

The [Lean proof](../../FormalSLT/Applications/EnsembleBrierRisk.lean) checks
the identity, pair moments, blended empirical loss and risk bound. In the
anytime calculation each pair uses the empirical-Bernstein bound with the
uniform-prior penalty `log(K²)`. The fixed comparison uses a two-sided
Hoeffding bound with a union bound over the same pairs. The proof stores
symmetric pairs once. Runtime and proof size grow quadratically with the
number of models. Numeric inputs should use a modest common denominator.
The parser limits numeric literals and exponents to 512 characters and
512 in magnitude respectively, and the common forecast denominator to
3,100 bits. Use scaled integers for high-precision exports.

## What the certificate assumes

The rows, each containing the outcome and **all** forecasts together, must be
independent draws from one distribution. Fix the forecast rules and the list of
candidate columns before examining evaluation outcomes. The forecasts within
a row can be dependent. The time-uniform empirical-Bernstein theorem covers all
prefix lengths from two onward and every candidate, so both the reporting time
and the selected model may depend on earlier results.

Lean checks the count and first two moments in each encoded histogram,
the rational upper endpoint, and the theorem connecting it to expected risk
on iid paths matching the recorded losses. The CSV parser and
replay bind the histogram to the file. Data collection, iid sampling, and
prediction timing are assumptions supplied by the user.

The optional fixed-sample comparator uses a two-sided Hoeffding bound and a
union bound over the models or model pairs. Both methods use the same
forecast, sample, and failure probability. Each endpoint has its own coverage guarantee.
Choosing the smaller endpoint after inspection requires a separate joint
error budget.

## Reproduce the email benchmark

The [UCI Spambase replay](../../benchmark/README.md#weighted-forecasts-on-held-out-email)
checks an equal-weight blend on 2,398 held-out emails and gives the training
and split details. To check the optimized blend from the tracked predictions,
use the command below. Its [receipt](generated/spambase-ensemble-v1/certificate.json)
and [Lean proof](generated/spambase-ensemble-v1/CheckRisk.lean) are checked in CI.

```sh
bin/formalslt verify-iid-risk benchmark/output/spambase-ensemble-v1.csv \
  --models words typography --scale 10000 --fixed-horizon 2398 \
  --optimize-weights --receipt applications/brier_monitor/generated/spambase-ensemble-v1
```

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

For the same rows with data-selected weights, run
`python3 benchmark/occupancy_iid_certificate.py --optimize-weights --out occupancy-blend`.
The blend gave the sensor model weight 28541/34798. Its observed Brier loss
was 0.057523 and its expected loss under the empirical resampling law was
0.058293. The anytime upper bound was 0.092024 and the fixed upper bound
was 0.082598. These results describe one seeded draw.
