# Public API stability

FormalSLT v0.5 retains the four v0.2 imports and the 19 checked signatures
below. Its downstream package also checks a
[worked predictor selection proof](../tests/downstream/Downstream/SelectedPredictor.lean)
through the stochastic-dynamics import. It specializes
`exists_trajectoryHalfTiltPACBayes_ordinaryRisk_selected_event` to two models.

## Supported imports

FormalSLT supports four topic imports:

- `FormalSLT.PACBayes`
- `FormalSLT.Sequential`
- `FormalSLT.StochasticDynamics`
- `FormalSLT.VC`

The 19 declarations below are the v0.2 allowlist. The four isolated
files under `examples/stable_imports/` import one topic each and check the
corresponding declaration types and axiom sets. The committed signature
snapshot is normative; prose summaries are not substitutes for Lean theorem
statements.

### PAC-Bayes

- `FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch.exists_continuousInfiniteEmpiricalBernstein_event`
- `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayes.exists_continuousForwardPredictableMeanBesselPACBayes_event`
- `FormalSLT.PACBayes.ForwardBesselPACBayesCountable.exists_countableForwardBesselPACBayes_event`
- `FormalSLT.PACBayes.ForwardBesselPACBayesCountable.exists_geometricForwardBesselPACBayes_allTime_vanishing_event`
- `FormalSLT.PACBayes.TimeUniform.timeUniformPACBayes_tiltMixture_allPosteriors_bound`

### Sequential inference

- `FormalSLT.AnytimeValid.eProcess_typeI_control`
- `FormalSLT.AnytimeValid.exists_forwardEmpiricalBernsteinLowerTiltCatalog_selected_event`
- `FormalSLT.AnytimeValid.SelectionCost.selectedWeightedScore_expectation_le_one`
- `FormalSLT.AnytimeValid.AllocationLogLog.frequently_geometricEpoch_loglogCost`
- `FormalSLT.AnytimeValid.UniversalBoundaryLowerBound.fairSign_anytimeBoundary_frequently_ge_mul_sqrt`

### Stochastic dynamics

- `FormalSLT.StochasticDynamics.exists_trajectoryCountableEmpiricalBernsteinPACBayes_allTime_vanishing_event`
- `FormalSLT.StochasticDynamics.exists_stationaryPoissonDepthSelection_allTime_vanishing_event`
- `FormalSLT.StochasticDynamics.exists_selectedCanonicalEmpiricalStationaryCatalog_event`
- `FormalSLT.StochasticDynamics.exists_stationaryTargetPolicyOPE_event`
- `FormalSLT.StochasticDynamics.exists_continuousMeasurableTrajectoryEmpiricalBernsteinPACBayes_event`
- `FormalSLT.StochasticDynamics.markovPACBayes_tiltMixture_prequentialRisk_certificate_initialLaw`

### VC theory

- `FormalSLT.VC.VCDimension.sauerShelahFiniteSetFamily`
- `FormalSLT.VC.VCRademacher.empiricalRademacherComplexity_le_massart_effective`
- `FormalSLT.VC.VCSampleComplexity.vc_erm_excessRisk_tail`

For patch releases from v0.2.x through v0.5.x, supported import paths and allowlisted
declaration names and types will remain source compatible. Their public axiom
set will not expand beyond `propext`, `Classical.choice`, and `Quot.sound`.
Proof bodies and internal import structure may change.

The root `FormalSLT` import remains a convenience umbrella, but its complete
transitive namespace is not frozen. Individual implementation modules and
declarations outside the allowlist remain usable but are not covered by this
compatibility promise.

## Current `main` additions

The following endpoints joined the public topic umbrellas between v0.2.0 and
v0.3.0. Their proof checkers and the downstream example exercise specific
uses. The patch-level signature guarantee covers the 19 declarations above.

### Sequential inference

- `FormalSLT.AnytimeValid.wealthWeightedBet_eProcess_of_positive_factors`
- `FormalSLT.AnytimeValid.countableSleepingMasterBet_eProcess`
- `FormalSLT.AnytimeValid.countableSleepingMaster_logWealth_regret_le`

### PAC-Bayes

- `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayes.exists_forwardPredictableStrategyPACBayes_shared_constantMean_factorized_ordinaryRisk_event`
- `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayesCountable.exists_countableForwardPredictableStrategyPACBayes_event`
- `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayesCountable.exists_countableForwardPredictableStrategyPACBayesFinitePrefixOracle_event`
- `FormalSLT.PACBayes.ForwardBesselPACBayesOracle.exists_growingPrefixForwardBesselPACBayesOracle_event`
- `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable.exists_countableContinuousForwardPredictableMeanBesselPACBayes_event`
- `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle.exists_continuousGrowingPrefixForwardBesselPACBayesOracle_event`

### Stochastic dynamics

- `FormalSLT.StochasticDynamics.exists_trajectoryGrowingPrefixForwardBesselPACBayesOracle_event`
- `FormalSLT.StochasticDynamics.exists_continuousMeasurableTrajectoryGrowingPrefixForwardBesselPACBayesOracle_event`

The finite product-catalog endpoint permits post-data model and strategy
posteriors and charges separate finite KL terms while returning an ordinary
posterior conditional-risk bound when strategies are shared across models. The
countable strategy master instead selects one atom from a fixed catalog and
charges its declared log-weight cost. The growing-prefix oracle specializes a
geometric tilt catalog to an observable boundary with an explicit LIL-order
envelope. The measurable lift supports arbitrary measurable hypothesis and
trajectory-state spaces and eligible continuous posterior measures. Its width
tends to zero only under the stated pathwise posterior-KL rate. The selected
atom is not an all-real optimizer or a selected e-process, and its exact
real-valued argmin is noncomputable. Separately, the exact wealth-weighted
masters compute over a supplied finite catalog or a dyadically weighted
countable sleeping-expert catalog and compete with every active declared
expert. They do not optimize over a continuum or provide parameter-free
coin-betting.

### PAC-Bayes for a general observation law (v0.4.0)

v0.4.0 adds one family of results to `FormalSLT.PACBayes`. The main theorem is
`exists_generalInfiniteEmpiricalBernstein_event`. Around it sit a
finite-hypothesis form (`exists_finiteHypothesisEmpiricalBernstein_event`), a
form for a model chosen under a uniform prior
(`exists_uniformSelectedHypothesisEmpiricalBernstein_event`), a Gibbs-posterior
form (`exists_gibbsPosteriorEmpiricalBernstein_event`) and two forward forms
(`exists_generalForwardFixedTiltEmpiricalBernstein_event` and its selected-tilt
companion). The [theorem map](theorem-map.md) gives the module and role of
each, and the [v0.4.0 release notes](releases/v0.4.0.md) show how to use them.

These results take IID observations from any probability measure on a
measurable space and a loss with values in `[0, 1]` that is jointly measurable
in the hypothesis and the observation. Each returns one event of mass at most
`delta` that serves every sample size in its stated range: `n >= 4` for the
selected-tilt forward bound and `n >= 2` for the others. The general and
forward forms cover every posterior that is absolutely continuous with respect
to the prior with an integrable log-likelihood ratio. The Gibbs form covers
the Gibbs posterior at a temperature that may depend on the data and on `n`.
The finite-hypothesis forms state the event with a finite sum; under a uniform
prior on `K` hypotheses, one chosen after looking at the data pays `log K`.
None of them covers dependent observations or unbounded losses.

### Python and independent verification (v0.6.0)

The [Python API](../python/README.md) and the opt-in application modules
are outside the 19 protected signatures. Existing stitched receipts retain
their v0.5.0 profile. The [new procedures](releases/v0.6.0.md) have distinct
profiles. A reviewer must supply the original protocol.

### Risk certificates for binary forecasts (v0.5.0)

The [CSV guide](../applications/brier_monitor/iid-risk.md) covers two opt-in
modules. `FormalSLT.Applications.IidBrierRiskCertificate` bounds expected
Brier loss after selecting a predictor. In
`FormalSLT.Applications.EnsembleBrierRisk`, `anytime_blend_event` covers
all convex weights at every prefix of length at least two. The
`fixed_blend_event` theorem covers all convex weights at a prespecified
sample size. The [v0.5.0 release notes](releases/v0.5.0.md) include replay
commands. The patch-level signature guarantee covers the 19 declarations
listed above.

## Deprecation

A renamed or improved endpoint receives a new canonical declaration. The old
name remains as an alias or theorem-faithful wrapper for the rest of the
current minor release, is marked with Lean's `@[deprecated]` attribute, and is
listed in release notes. A patch release does not remove a supported
declaration.

If a theorem is strengthened, the old theorem type is retained as a corollary;
the old name is not silently redirected to a different statement. Removal may
occur only in a later minor release and must be announced. A correctness
defect may require an immediate documented exception.

## v0.1 compatibility

`examples/CheckV01Usability.lean` preserves the documented June v0.1
quickstart surface. CI also replays the exact Lean examples shipped in the
annotated `v0.1.0` tag against the current library. This is a
source-compatibility guarantee for those published examples, not for every
unlisted internal declaration.

The two historical Bousquet-Elisseeff declarations with `azuma` in their names
are retained as deprecated wrappers with their exact v0.1 theorem types. Their
canonical replacements prove sharper thresholds.

## Verification

From the repository root:

```bash
lake exe cache get
lake build FormalSLT
make api
make downstream
```

`make api` compares the current 19 signatures and axiom reports with the
committed v0.2 snapshot, compares the two deprecated compatibility theorem
types with their own v0.1 snapshot, checks the current showcase and v0.1
quickstart, replays all exact v0.1.0 examples, and requires exact-name parity
across this allowlist, the literature ledger, the theorem map, and the four
isolated import checkers. `make downstream` builds a separate Lake package
that consumes only the four topic imports.
