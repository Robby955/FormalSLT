# Changelog

## v0.6.0

- Added a Python package for binary forecasts, standalone HTML reports and
  an independent Lean checker for receipts and integer CSV rows.
- Added fixed quarter-tilt, product-posterior and adaptive procedures. Proved
  the rounded comparison between product and quarter for forecast blends.
- Added portable and native wheel build recipes and a reproducible example
  that rejects an understated bound.

The [v0.6.0 release notes](docs/releases/v0.6.0.md) explain method selection,
installation and verification.

## v0.5.0

- Added `iid-risk` and `verify-iid-risk` to issue and replay Lean certificates
  for the expected Brier loss of a selected model or a weighted probability
  forecast. The anytime guarantee covers data-dependent convex weights.
- Added a two-model optimizer. Lean verifies that its weights minimize the
  quadratic upper bound built from the pairwise error products.
- Added a held-out UCI Spambase benchmark, an ensemble replay of the occupancy
  forecasts, and a fixed-horizon Hoeffding comparison for both.
- Checked a Gibbs posterior example against StatsMLlib on Lean 4.35.0.

The [v0.5.0 release notes](docs/releases/v0.5.0.md) include verification
commands and assumptions.

## v0.4.0

- Extended the all-sample-size empirical-Bernstein PAC-Bayes bound from
  finite-valued observations to IID observations from any probability
  measure on a measurable space, for a `[0,1]` loss that is jointly
  measurable in the hypothesis and the observation.
  `exists_generalInfiniteEmpiricalBernstein_event` keeps the constants and
  complexity term of the finite-observation theorem and recovers its
  statement. Lean examples cover squared-loss regression with real-valued
  observations and a numerical receipt with a bound below one.
- Added a finite-hypothesis form of that bound. One event bounds the risk of
  every model at every sample size, so a model chosen after looking at
  real-valued scores pays `log K` among `K` models. A downstream example
  selects between two models.
- Added the same bound for the Gibbs posterior on an arbitrary hypothesis
  space, with a temperature that may depend on the data and the sample size.
  For a nonnegative temperature `lam` the divergence term is at most `lam`,
  and the Gibbs posterior minimizes `lam * Rhat + KL` over all posteriors.
  A Lean example checks a risk bound below `7/20` for a posterior with a
  density.
- Added a forward bound for iid observations from an arbitrary law and an
  arbitrary measurable hypothesis space. At one tilt in `(0,1)` the
  confidence term is `log(1/delta)` at every sample size, and a countable
  catalog of tilts lets the tilt be chosen after looking at the data. With
  the tilt selected from the geometric catalog there is nothing to tune and
  the width is one square-root expression at every `n >= 4`. The widths use
  the Bessel variance of the losses. Lean examples check risk bounds below
  `29/100` and `3/10`.
- Added a replay benchmark that evaluates the bound at every sample size on
  real-valued streams, including rows resampled from the tracked occupancy
  predictions.
- The numerical receipts for the general-observation bounds now state, for
  one event, the guarantee of the theorem, that the exhibited path lies off
  the event, and a rational ceiling on the right-hand side of the bound at
  that path. The risk bound follows from these three.
- Replaced the overview film with a 38-second introduction in plain words.
  The README now opens by saying what the library is.

The [v0.4.0 release notes](docs/releases/v0.4.0.md) give the main theorem,
the downstream example, the replay command and compatibility details.

## v0.3.0

- Added all-time trajectory risk bounds that allow model selection after
  observing a prefix. A downstream Lean example compares two predictors and
  derives the selected predictor’s conditional-risk bound with a `log 2`
  selection cost.
- Added predictable betting mixtures, including a computable mixture over
  countably many sleeping experts, and bounds that account separately for
  the choice of model and betting strategy.
- Added the Brier monitor CLI and retrospective GJP and UCI occupancy
  applications. The occupancy replay checks a bound of `18317/250000`
  from the tracked protocol, certificate and 8,224-row prediction stream.

See the [v0.3.0 release notes](docs/releases/v0.3.0.md) for the Lean
example, replay command, assumptions and compatibility details.

## v0.2.0 - 2026-08-24

### Learning theory

- Expanded finite-sample Rademacher, VC, stability, metric-entropy, and
  chaining results, with executable examples and explicit assumptions.
- Added a four-topic stable import surface and a checked 19-declaration
  compatibility allowlist.
- Retained the published v0.1 examples and deprecated compatibility wrappers
  for the two renamed Bousquet--Elisseeff declarations.

### PAC-Bayes and anytime-valid inference

- Added all-sample-size empirical-Bernstein PAC-Bayes bounds for IID data.
- Added forward predictable-mean and variance-proxy interfaces for sequential
  use.
- Added e-process, mixture, stitched-boundary, and adaptive-selection
  components, including a polynomial stitched iterated-logarithm bound.
- Added rational witness checks that exercise the numerical boundary formulas.

### Adaptive and dependent data

- Added PAC-Bayes guarantees for adaptive trajectories with finite hypothesis
  catalogs and with arbitrary measurable state and hypothesis spaces.
- Added finite-state stationary-risk bounds using Poisson corrections,
  Dobrushin contraction, and empirical transition confidence.
- Added predeclared candidate-kernel and depth selection, target-policy
  evaluation, and finite controlled-process adapters.
- Added checked random-refresh and controlled-queue applications. The
  controlled-queue receipt is retrospective and conditional on its specified
  refresh-family model.

### Documentation and verification

- Added theorem-oriented documentation, declaration search, a concept index,
  literature and assumption ledgers, focused checker files, and an overview
  film.
- Added Linux and macOS downstream consumers for the supported imports.
- Added fail-closed checks for public signatures, axiom sets, statement
  fidelity, witness quality, module reachability, and generated artifacts.
- Added exact-tag identity receipts and deterministic source/documentation
  release assets.

See the [v0.2.0 release notes](docs/releases/v0.2.0.md) for installation,
verification, and scope boundaries.

## v0.1.0 - 2026-05-08

- First public FormalSLT source tag. No GitHub Release or DOI was issued for
  this version.
- Finite-sample statistical-learning foundations spanning Rademacher
  complexity, VC theory, concentration, PAC-Bayes, stability, and initial
  sequential-inference interfaces.

[Unreleased]: https://github.com/Robby955/FormalSLT/compare/v0.5.0...HEAD
[v0.5.0]: https://github.com/Robby955/FormalSLT/compare/v0.4.0...v0.5.0
[v0.4.0]: https://github.com/Robby955/FormalSLT/compare/v0.3.0...v0.4.0
[v0.3.0]: https://github.com/Robby955/FormalSLT/compare/v0.2.0...v0.3.0
[v0.2.0]: https://github.com/Robby955/FormalSLT/compare/v0.1.0...v0.2.0
[v0.1.0]: https://github.com/Robby955/FormalSLT/tree/v0.1.0
