# FormalSLT

[![CI](https://github.com/Robby955/FormalSLT/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/Robby955/FormalSLT/actions/workflows/ci.yml)
[![Docs](https://github.com/Robby955/FormalSLT/actions/workflows/docs.yml/badge.svg?branch=main)](https://robby955.github.io/FormalSLT/)
[![Release](https://img.shields.io/github/v/release/Robby955/FormalSLT)](https://github.com/Robby955/FormalSLT/releases/latest)
[![Lean 4](https://img.shields.io/badge/Lean-4.32.2-blue.svg)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-905b958-blueviolet.svg)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](./LICENSE)

FormalSLT is a library of mathematical proofs about machine learning, checked
step by step by a computer (Lean 4). It covers how far to trust a model's
measured error: on new data, after picking the best of several models, and
when results are checked again and again.

It develops reusable results in VC and Rademacher theory, metric entropy and
chaining, PAC-Bayes bounds, confidence sequences and e-processes, and learning
from adaptive or dependent trajectories. The goal is a coherent Lean
foundation in which classical learning theory and newer sequential methods can
be composed and extended.

For a worked example, start with two predictors scored on the same stream.
At each reporting time, select the one with lower observed loss. The
[downstream Lean example](./tests/downstream/Downstream/SelectedPredictor.lean)
bounds that predictor’s average conditional risk along the observed prefix.
The [occupancy replay](./applications/brier_monitor/README.md#replay-the-occupancy-certificate)
uses the same theorem to check a Brier-risk upper bound of 0.073268 over
8,224 observations.

[Documentation](https://robby955.github.io/FormalSLT/) ·
[Theorem map](./docs/theorem-map.md) ·
[Search declarations](https://robby955.github.io/FormalSLT/search.html) ·
[Install](#install)

## Overview video

<p align="center">
  <a href="https://robby955.github.io/FormalSLT/#overview-film">
    <img src="media/formalslt-overview/delivery/formalslt-overview-poster.jpg" width="960" alt="FormalSLT overview film: mathematical proofs about machine learning, checked by a computer">
  </a>
</p>

Thirty-eight seconds in plain words: what FormalSLT is, why it exists, how it
works, and one example from the library.

[Play the film](https://robby955.github.io/FormalSLT/#overview-film) ·
[Transcript](./media/formalslt-overview/TRANSCRIPT.md) ·
[Source and receipt](./media/formalslt-overview/)

## Theorem film: one event from sample size four onward

<p align="center">
  <a href="https://robby955.github.io/FormalSLT/#stitched-lil-film">
    <img src="media/stitched-lil-result-film/delivery/stitched-lil-result-poster-1920x1080.png" width="960" alt="Stitched LIL theorem film: one event controls every sample size from four onward">
  </a>
</p>

A fixed-time bound assumes one fixed look. This Lean theorem gives one
measurable event `G`, with `mu.real(G) >= 1 - delta`, on which the running mean
of bounded, conditionally centered adapted increments stays inside an explicit
boundary for every sample size `n >= 4`. The increment bound,
conditional-centering equality, and conditional second-moment inequality are
stated almost everywhere.

[Watch the theorem film](https://robby955.github.io/FormalSLT/#stitched-lil-film) ·
[Lean theorem](./FormalSLT/AnytimeValid/PolynomialStitchedLIL.lean) ·
[checker](./examples/CheckPolynomialStitchedLILMeasurableEvent.lean) ·
[claim receipt](./media/stitched-lil-result-film/claim-receipt.json) ·
[film source](./media/stitched-lil-result-film/)

## Results

### Classical learning theory

FormalSLT includes Sauer-Shelah bounds for finite set families, VC-based
uniform-deviation and ERM excess-risk bounds for binary zero-one loss,
finite-sample Rademacher symmetrization, Massart bounds, contraction,
linear-predictor bounds, and metric-entropy estimates. Its chaining results
reach total-bounded spaces and continuous entropy-integral bounds while
keeping the required boundary, separability, and modulus assumptions explicit.

[VC source](./FormalSLT/VC/) ·
[Rademacher source](./FormalSLT/Rademacher/) ·
[chaining source](./FormalSLT/Covering/) ·
[theorem map](./docs/theorem-map.md)

### Anytime PAC-Bayes and empirical Bernstein

For an infinite IID sequence, one event controls every sample size `n ≥ 2` and
every admissible posterior. The bound uses Bessel sample variance and
measure-theoretic KL divergence, and the observations may follow any
probability law on a measurable space. A separate forward construction handles
predictable residuals for sequential use. One countable
master e-process can also cover a fixed catalog of history-dependent,
predictable tilt strategies. A finite product-catalog theorem goes further:
both the model and strategy posterior may be chosen after observing the path,
with separate KL costs, and a shared-strategy corollary returns ordinary
posterior conditional risk. A second countable master mixes a fixed positive
catalog of scalar tilts over arbitrary measurable hypothesis spaces and
eligible continuous posterior measures. The all-sample IID result is uniform
over sample size, but it is not an optional-stopping theorem.

The sequential layer also has exact executable wealth-weighted masters. A
finite master adapts among supplied predictable betting strategies, while a
countable sleeping-expert construction evaluates only the active prefix and a
closed-form tail. Both compete with every active declared expert; neither is a
parameter-free continuum coin-betting result.

[Lean source](./FormalSLT/PACBayes/ContinuousInfiniteEmpiricalBernsteinStitch.lean) ·
[checker](./examples/CheckContinuousInfiniteEmpiricalBernsteinStitch.lean) ·
[positive-KL example](./examples/CheckContinuousInfiniteEmpiricalBernsteinGaussianWitness.lean) ·
[general observation law](./FormalSLT/PACBayes/GeneralObservationInfiniteEmpiricalBernsteinStitch.lean) ·
[real-valued example](./examples/CheckGeneralObservationInfiniteEmpiricalBernsteinWitness.lean) ·
[model--strategy posterior](./FormalSLT/PACBayes/ForwardPredictableStrategyPACBayes.lean) ·
[predictable-strategy master](./FormalSLT/PACBayes/ForwardPredictableStrategyPACBayesCountable.lean) ·
[measurable countable master](./FormalSLT/PACBayes/ContinuousForwardPredictableMeanBesselPACBayesCountable.lean) ·
[computable betting master](./FormalSLT/AnytimeValid/CountableSleepingPredictableBettingMixture.lean)

### Adaptive trajectories

One event can allow the posterior and tilt to depend on the observed prefix
and time. The growing-prefix oracle now supports arbitrary measurable state
and hypothesis spaces: it minimizes the exact observable boundary over the
declared geometric tilts available at the reporting time and bounds it by an
explicit LIL-order envelope. Its width tends to zero under the displayed
pathwise posterior-KL rate. The trajectory result starts from a deterministic
initial state and bounds monitored conditional risk, not stationary or future
deployment risk.

[finite-state source](./FormalSLT/StochasticDynamics/TrajectoryEmpiricalBernsteinPACBayesCountable.lean) ·
[observable oracle](./FormalSLT/StochasticDynamics/TrajectoryForwardBesselPACBayesOracle.lean) ·
[measurable-space oracle](./FormalSLT/StochasticDynamics/ContinuousMeasurableTrajectoryForwardBesselPACBayesOracle.lean) ·
[trajectory oracle receipt](./examples/CheckTrajectoryEmpiricalBernsteinPACBayesCountableInformative.lean) ·
[measurable oracle checker](./examples/CheckContinuousMeasurableTrajectoryForwardBesselPACBayesOracle.lean)

### Stationary and Markov risk

Prequential bounds combine with finite-depth Poisson corrections to control
stationary risk. One route uses a known contracting kernel. The empirical route
uses a finite catalog of contracting candidates and requires every source row
to be visited. A selected empirical contraction bound below one additionally
proves uniqueness of the true invariant law.

[known-kernel source](./FormalSLT/StochasticDynamics/StationaryPoissonDepthSelection.lean) ·
[candidate-family source](./FormalSLT/StochasticDynamics/EmpiricalStationaryCatalog.lean) ·
[worked checker](./examples/CheckEmpiricalStationaryCatalogInformative.lean)

### Controlled queue

For a 24-state controlled queue, the generic transition bound allocates
confidence across `48 × 48 × 2 = 4,608` coordinates. Under a specified
one-parameter refresh model, a single destination-hit statistic has a
row-independent conditional mean, and Lean proves that its parameter
discrepancy equals physical-row total variation. This example is retrospective
and conditional on the refresh model; it does not test family membership.

[application](./applications/controlled_queue/README.md) ·
[design](./docs/controlled-queue-application-design.md) ·
[Lean receipt](./FormalSLT/Applications/ControlledQueueSharpStructuredRetrospectiveReceipt.lean)

## Install

FormalSLT currently uses Lean 4.32.2 and Mathlib 4.32.2. The stable topic
imports are:

```lean
import FormalSLT.PACBayes
import FormalSLT.Sequential
import FormalSLT.StochasticDynamics
import FormalSLT.VC
```

To install v0.4.0, add the tagged dependency to your Lake project.

```lean
require «formal-slt» from git
  "https://github.com/Robby955/FormalSLT.git" @ "v0.4.0"
```

For unreleased work, pin a full commit SHA that you have reviewed rather than
the moving branch.

Then run:

```bash
lake update
lake exe cache get
lake build
```

[v0.4.0 release notes](./docs/releases/v0.4.0.md) ·
[Published releases](https://github.com/Robby955/FormalSLT/releases)

## Repository layout

- `FormalSLT/PACBayes`: PAC-Bayes inequalities and change-of-measure tools
- `FormalSLT/Rademacher`: symmetrization, contraction, and generalization bounds
- `FormalSLT/Covering`: metric entropy and chaining
- `FormalSLT/Sequential`: confidence sequences, e-processes, and Ville bounds
- `FormalSLT/StochasticDynamics`: adaptive paths, kernels, and stationary risk
- `FormalSLT/VC`: VC dimension, growth functions, and uniform convergence
- `examples`: small checker files for public results
- `applications`: end-to-end worked examples

## Verify

```bash
lake exe cache get
lake build FormalSLT
make examples
make tutorials
make api
make downstream
```

[Verification details](https://robby955.github.io/FormalSLT/readers/verification/)

## Papers and references

- [A Machine-Checked Anytime-Valid Confidence Sequence by the Method of Mixtures](https://github.com/Robby955/anytime-valid-mixture-cs/blob/main/paper/sneiderman-copa2026-anytime-valid-mixture-cs.pdf),
  accepted poster at [COPA 2026](https://copa-conference.com/copa2026/)
  ([artifact and reproduction](https://github.com/Robby955/anytime-valid-mixture-cs))
- [From Agents to Axioms: Verifier-Gated Lean Formalization for Statistical Learning Theory](https://openreview.net/pdf?id=EsEqPLc0ef),
  [ICML 2026 AI for Math workshop](https://icml.cc/virtual/2026/82571)
- [Literature notes](./docs/LITERATURE.md)
- [Source map](./docs/references.md)

To cite the v0.4.0 software, use Robert Sneiderman (2026),
*FormalSLT: Formal Statistical Learning Theory in Lean 4*, version 0.4.0.
[Tagged source](https://github.com/Robby955/FormalSLT/tree/v0.4.0) ·
[Citation metadata](./CITATION.cff)

## Contributing

See [CONTRIBUTING.md](./CONTRIBUTING.md) and the
[good first issues](./docs/good-first-issues.md).

## License

MIT. See [LICENSE](./LICENSE).
