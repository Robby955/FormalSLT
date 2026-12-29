# FormalSLT for Python

Check the expected Brier loss of a selected model or a convex blend of binary probability forecasts. Python issues a report and a fixed Lean checker independently recalculates it from the rounded prediction rows. Failed checks raise an exception. The package has no third-party Python runtime dependencies.

## Install

Use Python 3.10 or newer. If you have built the Apple Silicon wheel on macOS 15 or newer, install it in a virtual environment.

```sh
python3 -m venv .venv
source .venv/bin/activate
python -m pip install ./formalslt-0.6.0-py3-none-macosx_15_0_arm64.whl
```

The native wheel includes the compiled verifier. For the portable build, use a trusted checkout of **this revision** and the pinned Lean 4.32.2 toolchain. The v0.5.0 tag predates these modules. Run the following from the checkout root.

```sh
lake exe cache get
lake build FormalSLT.Applications.ProductBrier FormalSLT.Applications.VerifiedBrierFixed
python3 -m pip install .
export FORMALSLT_ROOT="$PWD"
```

An explicit `FORMALSLT_ROOT` selects the source checker even in a native installation. The source checker executes the selected project's Lake configuration. Only set it to your own trusted checkout. Leave it unset for the bundled checker.

## Check a forecast file and export a report

Use a canonical integer CSV with the exact header `outcome,tree,logistic` for this example.
Each data row is a binary outcome and two probability numerators between 0 and 10000.
Use ASCII, LF after every line, no quotes or leading zeroes, and no additional columns.
The caller supplies the scale. A numerator of 9250 means 0.925 at this scale.

```python
import formalslt

options = dict(models=["tree", "logistic"], scale=10_000, method="adaptive",
               selection="optimize", confidence=0.95)
report = formalslt.certify_csv("forecasts.csv", **options)
print(report.weights, report.applied_method, report.anytime_upper)
print(report.component_bounds)
report.save("review")
report.write_html("report.html", title="Held-out forecasts")
checked = formalslt.verify("review", csv="forecasts.csv", **options)
assert checked == report
```

Pass `expected_sha256=` with an independently retained hex digest to pin the CSV before issuance or review. The original file bytes are preserved. Both save operations require a new path. HTML export reruns the checker on the in-memory snapshot, then writes a single page with no prediction rows, scripts or network requests. It includes model names, digest and a suggested verification command. An optional title is supplied by the user and has no role in verification. Check the original protocol independently. Opening or editing HTML does not run the verifier. Use `verify` to check files on disk.

## Certify two scikit-learn models

Use held-out binary labels and aligned positive-class probabilities. Check the order of `classes_` before taking the second column. The [digits example](example_digits.py) trains and evaluates both models offline with scikit-learn.

```python
import formalslt

report = formalslt.certify(
    y_true=y_test,
    predictions={
        "logistic": logistic.predict_proba(X_test)[:, 1],
        "forest": forest.predict_proba(X_test)[:, 1],
    },
    confidence=0.95,
    selection="best",
    method="stitched",
)
print(report.selected_model, float(report.mean_brier), float(report.anytime_upper))
print(report.input_sha256)
report.verify()
report.save("review")
```

- `selection="best"` selects the first lowest observed loss in mapping order. Use `"weighted"` with one nonnegative weight per model summing exactly to one, or `"optimize"` for two models. The optimizer minimizes the computed upper bound before the final rounding step. Supply nonterminating weights as fractions.
- Supply one-dimensional aligned columns in row order. Index labels are ignored. Each forecast is read as a decimal or exact fraction and rounded to the nearest multiple of `1/scale`, with ties to even. The default scale is 1,000,000. The guarantee applies to the rounded forecaster.
- Reported scores and endpoints are exact Python fractions. A small sample can give an endpoint over one. In that case the known range already bounds loss by one.
- `report.verify()` checks the in-memory snapshot. Saving needs a new directory. **The saved CSV contains labels and individual forecasts.** Keep the bundle private unless the rows can be shared.

## Review independently

The reviewer supplies the original protocol, including model order. Preserve the input digest through an independent channel or supply an independently retained CSV. With just the bundle the check establishes internal consistency.

```python
import formalslt

reviewed = formalslt.verify(
    "review", models=["logistic", "forest"],
    confidence=0.95, selection="best", method="stitched",
)
print(reviewed.rows, reviewed.anytime_upper)
```

```sh
formalslt-verify review/predictions.csv --receipt review --models logistic forest --scale 1000000 --delta 1/20
```

To pin a file, use `csv=` or `expected_sha256=` in Python and `--expected-sha256` on the command line. The CLI returns 0 for verified, 1 for rejected and 2 for a usage or execution problem. In Python, invalid data or a rejected report raises `ValueError`, missing files raise `OSError` and checker failures raise `RuntimeError`. Lean unavailability never yields a verified report.

## Choose the procedure before looking

The target is expected squared probability error on a fresh row under the same iid law. Use a fixed catalog independent of the evaluation outcomes. Within one procedure, the guarantee covers all prefixes of length at least two and eligible model or weight choices. Repeatedly training on the evaluation outcomes, changing the catalog, or selecting the most favorable method requires additional statistical justification. The checker cannot establish iid sampling, chronology, file authenticity or the absence of leakage.

- For a blend, `method="product"` uses a fixed quarter tilt with a product posterior. Use `selection="optimize"` for two forecasts or `selection="weighted"` with explicit weights for any nonempty catalog. Verify using `--method product` plus `--optimize-weights` or `--weights`. On the same rows at the same confidence it is never looser than the original quarter blend for the same weights. The two-model optimizer preserves this comparison. The statement concerns upper bounds, not population loss. Single-model selection and stitched bounds are different comparisons. This option is separate from adaptive and its variance term need not vanish.
- Use `method="adaptive"` if you want the tighter of two checked procedures without choosing one after looking. For a 95% request, both children run at 97.5% confidence on the same bytes and catalog. Both must verify. The lower anytime endpoint wins, with stitched winning exact ties. The score and weights travel with that endpoint. This costs two checks and can be looser than a single method chosen in advance. The guarantee does not cover switching between winner selection and blending. If a fixed horizon is requested, each component's separate fixed comparison also runs at the component confidence. There is no joint guarantee across fixed and anytime claims. The JSON contains both child certificates. The verifier derives the choice without trusting a claimed winner. The CLI uses `--method adaptive`.
- The default `method="stitched"` preserves the v0.5.0 endpoint and converges as the sample grows. Python emits a compatible `CheckRisk.lean` for optional separate kernel replay by the original CLI. The package uses a fixed row checker and never executes this generated file.
- `method="quarter"` fixes the forward empirical-Bernstein tilt to one quarter. Its certificate contains only JSON and CSV. Use `--method quarter` for independent CLI verification. The endpoint can improve at intermediate sample sizes. Its variance term need not vanish.
- `fixed_horizon=N` adds the original Hoeffding comparison when the sample size was fixed in advance. Its guarantee is separate from the anytime claim.

The Lean kernel checks general soundness theorems at build time. The installed checker executes their decision procedures. Python handles protocol and JSON validation, SHA-256, and process I/O. The toolchain, runtime and installation remain trusted.

For model names starting with a hyphen, repeat `--model=NAME` in column order instead of passing `--models`. Pass independent iterators for each column or materialize them before reuse. Use an ordered list or tuple for weights. Mappings are rejected.

Only fresh standalone stitched issuance writes the optional generated proof. The stitched proof digest in adaptive or reopened reports is issuer metadata. The independent checker ignores the optional proof. Saving a reopened report does not copy that file. Report equality ignores the optional proof bytes.

## Why the product bound is smaller

Each convex blend induces a distribution on ordered pairs with masses wᵢwⱼ. For K forecasts, the fixed prior assigns 16 units to each diagonal entry and 1 unit to each other entry. The Lean theorem bounds relative entropy for every blend by log(K(K+15)/16), replacing log(K²). The variance multiplier is a rational ceiling on 4 log(4/3) − 1 instead of 1/6. No dataset-specific choice of tilt or prior is made at runtime. Each diagonal coefficient is a valid limit for a one-hot blend. The off-diagonal coefficients only have a guarantee after pooling with the product weights.

`FormalSLT.Applications.ProductBrier.blend_text_sound` covers the checked procedure. See `pool_le_quarter` and `optimal_le_quarter` in that namespace for comparisons including both rounds of upward rounding.

## Rebuild and test

From an initialized checkout with the checker modules built, the following commands use the installed portable wheel. Use separate Python processes for package tests and repository tests because the legacy dispatcher is also called `formalslt.py`.

```sh
python3 -m pip install build wheel pytest
python3 -m build --wheel
python3 -m pip install --force-reinstall dist/*-none-any.whl
FORMALSLT_ROOT="$PWD" python3 -I -m pytest -q python/tests
```

For a host-specific wheel, use Python 3.11 or later with Apple command line tools on Apple Silicon, or Clang and binutils on Linux x86-64 or AArch64. The build checks linked libraries and verifies the macOS ad hoc signature. Linux wheels target the build host and compatible systems. They carry no manylinux compatibility claim. License notices are collected from the pinned dependencies. Review the static linking and redistribution terms before public distribution.

```sh
python3 scripts/build_brier_native.py
python3 python/build_native_wheel.py dist/*-none-any.whl .lake/build/bin/verify-brier-rows
python3 -m pip install --force-reinstall --no-index --find-links dist formalslt==0.6.0
unset FORMALSLT_ROOT
python3 -I -m pytest -q python/tests
```
