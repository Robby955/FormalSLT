# FormalSLT Benchmarks

This directory contains small, reproducible Python benchmarks that accompany
the checked Lean surface. They use only the Python 3 standard library unless a
script says otherwise. Benchmark output is empirical evidence or repository
metadata, not an extension of the formal theorem statement.

## Weighted forecasts on held-out email

Two predictors estimate whether an email is spam from disjoint features.
The ensemble averages their probabilities, then scores that probability
against the binary outcome. Its mean Brier loss over 2,398 held-out emails
is **0.084836**, compared with **0.092027** for the word model and **0.122195**
for the typography model. Averaging the two losses would give **0.107111**.
These are sample means. The certificate bounds expected loss under the
assumption that the evaluation rows are iid given the fitted models.
Repeated messages and shared senders can violate that assumption. The
collection reflects one historical email environment.

From the repository root, use the [tracked forecasts](output/spambase-ensemble-v1.csv)
to issue and verify a certificate offline after building the checker.

```sh
python3 benchmark/spambase_ensemble.py --out spam-receipt
bin/formalslt verify-iid-risk benchmark/output/spambase-ensemble-v1.csv \
  --models words typography --weights 1/2 1/2 --scale 10000 \
  --fixed-horizon 2398 --receipt spam-receipt
```

The equal-weight forecast has a 95% anytime upper bound of **0.141606**
and a fixed-horizon upper bound of **0.117607**. The
[optimized receipt](../applications/brier_monitor/generated/spambase-ensemble-v1/certificate.json)
assigns 72553/112706 of the weight to the word model. Its observed loss was
**0.082341**, its anytime upper bound **0.139277**, and its fixed upper bound
**0.115111**. Lean checks that the chosen weights minimize the anytime
bound built from the rounded pairwise endpoints. The
[verification command](../applications/brier_monitor/iid-risk.md#reproduce-the-email-benchmark)
recreates the proof from the same rows.

To refit the two models, pass the [UCI archive](https://archive.ics.uci.edu/static/public/94/spambase.zip).
The script checks the SHA-256 of `spambase.data` and compares the regenerated
predictions byte for byte with the tracked CSV before running Lean.

```sh
python3 benchmark/spambase_ensemble.py --archive spambase.zip --out spam-refit
```

- **Split.** The script hashes the 57 input features in canonical rational
  form, excluding the label. A first SHA-256 byte below 128 assigns the row
  to evaluation. This keeps identical feature vectors together. Training uses
  2,203 emails and evaluation uses the remaining 2,398, including 946 spam
  messages. The source groups emails by outcome. The replay orders the
  evaluation rows by a separate hash of the original row number.
- **Models.** The word model groups emails by the presence of `remove`, `free`,
  `000`, `money`, `hp`, and `george`. The typography model uses the presence of
  `!` and `$`, a longest uppercase run of at least 10, an average run of at
  least 3, and at least 100 uppercase letters in total. Each bucket predicts
  its training spam rate with one extra count per class, rounded to the
  nearest 1/10,000 with ties to even. Both forecasts receive weight 1/2.

The forecast CSV adapts [Spambase](https://archive.ics.uci.edu/dataset/94/spambase)
by Mark Hopkins, Erik Reeber, George Forman and Jaap Suermondt (1999), UCI
Machine Learning Repository, [DOI 10.24432/C53G6X](https://doi.org/10.24432/C53G6X).
The dataset and derived CSV are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Continuous time-uniform PAC-Bayes CPU smoke test

`time_uniform_continuous_pac_bayes_smoke.py` exercises one exact synthetic
specialization of
`FormalSLT.PACBayes.TimeUniformContinuous.timeUniformContinuousPACBayes_bound`.
It uses:

- hypothesis space `R^d`;
- spherical Gaussian prior `N(0, sigma_p^2 I)`;
- fixed spherical Gaussian posterior `N(kappa a, sigma_q^2 I)` with `||a|| = 1`;
- iid observations `Z_i ~ N(0, 1)`;
- bounded loss `ell(theta, z) = 1{z <= a dot theta}`;
- a preregistered finite lambda grid with Bonferroni correction.

The posterior Gibbs population risk, per-observation posterior expected loss,
and spherical Gaussian KL are analytic. No posterior Monte Carlo is used. Each
posterior configuration is evaluated separately, so the script does not claim
a data-dependent posterior choice that the current process theorem does not
provide.

Fast deterministic checks:

```bash
python3 benchmark/time_uniform_continuous_pac_bayes_smoke.py --self-test
python3 benchmark/time_uniform_continuous_pac_bayes_smoke.py --quick
```

Default run:

```bash
python3 benchmark/time_uniform_continuous_pac_bayes_smoke.py
```

The default run uses 500 independent streams, horizon 2,000, familywise
`delta = 0.05` over the fixed lambda grid, and seed `20260802`. It writes:

- `benchmark/output/time_uniform_continuous_pac_bayes_smoke.json`
- `benchmark/output/time_uniform_continuous_pac_bayes_smoke.csv`

The script reports finite-horizon violation frequency, a Wilson interval,
bound tightness, the best observed prefix, and the fraction of horizon bounds
below one. It is a numerical implementation smoke test. It is not a Lean proof
check, a proof of empirical coverage, a data-dependent-posterior theorem, or a
neural-network generalization theorem.

## FormalSLT coverage inventory

`g4_coverage.py` inventories the theorem and lemma surface of FormalSLT by
category and emits a machine-regenerable coverage table and figure.

### Regenerating

```bash
python3 benchmark/g4_coverage.py
```

Outputs land in `benchmark/output/`:

- `coverage_table.txt` — plain-text, human-readable
- `coverage_table.csv` — machine-readable; import into any spreadsheet
- `coverage_figure.png` (or `.svg` if matplotlib is absent)

No dependencies beyond the Python 3 standard library are required.
`matplotlib` is used for the figure if present; otherwise a plain SVG bar chart
is written.

To point at a different source tree or output directory:

```bash
python3 benchmark/g4_coverage.py --src /path/to/FormalSLT --out /path/to/out
```

### What is counted

The script scans all `.lean` files under `FormalSLT/` (the library source
directory), skipping `Test/` and `Generated/` subdirectories. Each file is
routed to one of ten benchmark categories based on its directory path. The
script counts:

- `theorem` declarations (top-level, not inside namespaces with indent)
- `lemma` declarations (same)
- Lines of Lean code (total, including comments and blank lines)
- Whether any real `sorry` / `admit` tactic call appears (documentation
  mentions inside backtick spans and comment lines are excluded)

### Benchmark categories

| Category | What it covers |
|---|---|
| Concentration | Azuma, McDiarmid, sub-Gamma, Bennett |
| Rademacher | Symmetrization, contraction, high-prob bounds, ERM generalization |
| VC Theory | Sauer-Shelah, VC dimension, sample complexity |
| Covering / Dudley | Covering numbers, Dudley chaining, entropy integral |
| PAC-Bayes | McAllester, Seeger, Bernstein, KL, Gaussian certificates, compiler |
| Stability | Bousquet-Elisseeff uniform stability, RKHS regularised ERM |
| Anytime-Valid | Ville maximal inequality, sub-Gamma confidence sequences |
| Online-to-PAC | Cesa-Bianchi-Conconi-Gentile regret conversion |
| Probability Foundations | IID concentration, union bound, sub-Gaussian max, MGF |
| Flagship Meta | Test-time meta composition; online population decomposition |

### Peer library comparison columns

The CSV contains placeholder columns for three peer libraries. These are listed
because they appeared in reviewer feedback; **none of the peer coverage
numbers have been verified against the actual Lean sources**.

- **Sonoda et al. 2025** — arXiv:2503.19605, Lean 4, partial SLT formalization
- **Zhang-Lee-Liu 2026** — arXiv:2602.02285, Lean 4, partial SLT formalization
- **Karayel-Tan 2023** — AFP 2023, Isabelle/HOL (not Lean 4)

All peer columns are marked `TODO/UNVERIFIED` in the output. They must be filled
in manually after checking each library's source before any of this appears in
a paper or talk.

## Honest framing

FormalSLT is one of at least three Lean 4 projects formalizing aspects of
statistical learning theory. Nothing in the coverage inventory claims primacy
or completeness relative to peer libraries; it only reports what is present in
FormalSLT's source at regeneration time.

Generated benchmark outputs are local artifacts unless they are explicitly
reviewed and committed. Do not describe a smoke-test run as a formal proof or a
scientific validation study.

## Empirical-Bernstein flagship constants

`empirical_bernstein_flagship.py` evaluates the all-sample-size stitched
empirical-Bernstein theorem and fixed-sample comparators on identical balanced
Bernoulli inputs. It includes:

- the sharper dyadic-epoch and simpler sample-size forms of the stitched bound;
- FormalSLT's fixed-sample logarithmic-grid empirical-Bernstein bound;
- a fixed-budget McAllester/Hoeffding square-root comparator; and
- numerical upper inversion of the formalized Maurer/Seeger PAC-Bayes-kl
  inequality.

The generated report records every formula, the differing coverage regimes,
and a deterministic raw-ceiling nonvacuity scan. The PAC-Bayes-kl inversion is
floating-point bisection and is not itself Lean-checked.

```bash
python3 benchmark/empirical_bernstein_flagship.py --self-test
python3 benchmark/empirical_bernstein_flagship.py
```

The default run writes:

- `benchmark/output/empirical_bernstein_flagship.csv`
- `benchmark/output/empirical_bernstein_flagship.md`

## General-observation empirical-Bernstein replay

`general_observation_empirical_bernstein.py` replays the all-sample-size
empirical-Bernstein PAC-Bayes bound for a general observation law,
`FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch.exists_generalInfiniteEmpiricalBernstein_event`,
on streams of real-valued observations with squared loss:

- `uniform`: observations uniform on `[0,1]` and constant predictors;
- `slope`: a covariate and a response on the unit square, predictors
  `theta * x`;
- `occupancy_resampled`: rows drawn with replacement from the tracked UCI
  occupancy prediction file, with its two forecasting models as hypotheses and
  the Brier loss.

Each scenario has an exactly known population risk. On every stream the bound
is evaluated at every sample size from 2 to the horizon, for the prior, for a
point mass on the empirical risk minimizer, and for a Gibbs posterior, each
chosen after looking at the data. The report compares the bound with the truth
and counts the streams on which the bound failed at any sample size.

```bash
python3 benchmark/general_observation_empirical_bernstein.py --self-test
python3 benchmark/general_observation_empirical_bernstein.py --quick
python3 benchmark/general_observation_empirical_bernstein.py
python3 benchmark/general_observation_empirical_bernstein.py --check
```

By default the script replays 200 independent streams per scenario to horizon
4,096 with `delta = 0.05` and seed `20261202`, in about half a minute. It
writes:

- `benchmark/output/general_observation_empirical_bernstein.csv`
- `benchmark/output/general_observation_empirical_bernstein.md`

`--check` reruns the default configuration and compares it with the tracked
CSV file. The Python test suite runs the same comparison.

The hypothesis classes in the replay are finite, so its rows are instances of
`FormalSLT.PACBayes.GeneralObservationFiniteHypothesis.exists_finiteHypothesisEmpiricalBernstein_event`.
The rows for the empirical risk minimizer are instances of
`exists_uniformSelectedHypothesisEmpiricalBernstein_event`, where the selected
hypothesis pays `log K`. `examples/CheckGeneralObservationFiniteHypothesis.lean`
checks one numerical endpoint in Lean from summaries rounded up from the
resampled occupancy row at `n = 4096`.

To evaluate the bound on your own summaries, import `bound(n, rhat, vhat, kl,
delta)`. `rhat` and `vhat` are the posterior averages of each hypothesis's
sample mean and Bessel sample variance over the first `n` losses, and `kl` is
the Kullback-Leibler divergence of the posterior from the prior. The theorem
needs iid observations, a loss in `[0,1]` that is jointly measurable in the
hypothesis and the observation, a prior fixed before the data, and `n >= 2`.

The replay is floating-point evidence about one transcription of the theorem.
It covers a finite horizon and three posterior rules, so a failure count of
zero is consistent with the theorem and does not verify its probability
statement. The `occupancy_resampled` draws are iid by construction; the
chronological occupancy stream is not modelled as iid here.
