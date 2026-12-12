# Theorem Map

This page lists the public theorem spine by family. Names are Lean
declarations; modules are relative to `FormalSLT`.

## Stable v0.2 endpoint index

This compact index mirrors the 19-declaration stable allowlist in
[`api-stability.md`](api-stability.md). Topic imports are the supported public
entry points; implementation modules are relative to `FormalSLT`. The
committed signature snapshot remains normative for declaration types and
axiom sets. The v0.3 release retains the v0.2 signatures. The
three VC names are public aliases; the table lists their canonical
implementation modules.

| Declaration | Topic import | Implementation module | Role |
|---|---|---|---|
| `FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch.exists_continuousInfiniteEmpiricalBernstein_event` | `FormalSLT.PACBayes` | `PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch` | One event simultaneous over all `n >= 2` and all admissible posterior measures on an arbitrary measurable hypothesis space |
| `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayes.exists_continuousForwardPredictableMeanBesselPACBayes_event` | `FormalSLT.PACBayes` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayes` | One outer-mass event controls every `n >= 2`, eligible posterior measure, and atom of a finite predeclared tilt prior |
| `FormalSLT.PACBayes.ForwardBesselPACBayesCountable.exists_countableForwardBesselPACBayes_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardBesselPACBayesCountable` | One outer-mass event controls every `n >= 2`, finite posterior PMF, and atom of a positive normalized countable tilt catalog |
| `FormalSLT.PACBayes.ForwardBesselPACBayesCountable.exists_geometricForwardBesselPACBayes_allTime_vanishing_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardBesselPACBayesCountable` | Geometric catalog selection on one outer-mass event, with an exact selected boundary tending to zero |
| `FormalSLT.PACBayes.TimeUniform.timeUniformPACBayes_tiltMixture_allPosteriors_bound` | `FormalSLT.PACBayes` | `PACBayes.TimeUniformTiltMixture` | One outer-mass event controls every positive time, posterior PMF, and declared finite tilt atom |
| `FormalSLT.AnytimeValid.eProcess_typeI_control` | `FormalSLT.Sequential` | `AnytimeValid.EProcess` | Ville-based Type-I control for an e-process rejection event |
| `FormalSLT.AnytimeValid.exists_forwardEmpiricalBernsteinLowerTiltCatalog_selected_event` | `FormalSLT.Sequential` | `AnytimeValid.ForwardBesselProcess` | Path- and time-dependent selector form of the common finite-catalog event |
| `FormalSLT.AnytimeValid.SelectionCost.selectedWeightedScore_expectation_le_one` | `FormalSLT.Sequential` | `AnytimeValid.SelectionCost` | Expectation-at-most-one bound for a predeclared-weight correction and observation-dependent selector |
| `FormalSLT.AnytimeValid.AllocationLogLog.frequently_geometricEpoch_loglogCost` | `FormalSLT.Sequential` | `AnytimeValid.AllocationLogLog` | Explicit iterated-logarithm allocation cost along an unbounded geometric-epoch subsequence |
| `FormalSLT.AnytimeValid.UniversalBoundaryLowerBound.fairSign_anytimeBoundary_frequently_ge_mul_sqrt` | `FormalSLT.Sequential` | `AnytimeValid.UniversalBoundaryLowerBound` | Universal `sqrt n`-scale lower bound for valid deterministic one-sided fair-sign anytime boundaries |
| `FormalSLT.StochasticDynamics.exists_trajectoryCountableEmpiricalBernsteinPACBayes_allTime_vanishing_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.TrajectoryEmpiricalBernsteinPACBayesCountable` | Adaptive finite posteriors on one outer-mass event, with all-time validity and an exact selected boundary tending to zero |
| `FormalSLT.StochasticDynamics.exists_stationaryPoissonDepthSelection_allTime_vanishing_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.StationaryPoissonDepthSelection` | All-time stationary-risk validity on one outer-mass event, with a vanishing selected boundary |
| `FormalSLT.StochasticDynamics.exists_selectedCanonicalEmpiricalStationaryCatalog_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.EmpiricalStationaryCatalog` | Canonical finite invariant-PMF target on one outer-mass event, without a supplied invariant premise |
| `FormalSLT.StochasticDynamics.exists_stationaryTargetPolicyOPE_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.StationaryTargetPolicyOPE` | One outer-mass event controls every `n >= 2`, posterior PMF, and finite declared tilt atom |
| `FormalSLT.StochasticDynamics.exists_continuousMeasurableTrajectoryEmpiricalBernsteinPACBayes_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.ContinuousMeasurableTrajectoryEmpiricalBernsteinPACBayes` | Deterministic-start measurable-space trajectory certificate on one outer-mass event over all `n >= 2`, eligible posteriors, and finite tilt atoms |
| `FormalSLT.StochasticDynamics.markovPACBayes_tiltMixture_prequentialRisk_certificate_initialLaw` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Finite-state certificate for a supplied initial PMF, simultaneous over positive times, posteriors, and tilt atoms |
| `FormalSLT.VC.VCDimension.sauerShelahFiniteSetFamily` | `FormalSLT.VC` | `VC.Dimension` | Sauer-Shelah binomial-sum bound for finite set families |
| `FormalSLT.VC.VCRademacher.empiricalRademacherComplexity_le_massart_effective` | `FormalSLT.VC` | `VC.Rademacher` | Effective-class Massart bound |
| `FormalSLT.VC.VCSampleComplexity.vc_erm_excessRisk_tail` | `FormalSLT.VC` | `VC.SampleComplexity` | Effective-growth ERM excess-risk tail with sharp concentration term; the binary zero-one bridge supplies the VC premise separately |

## Current `main` endpoint index

The v0.3 topic umbrellas expose these additional results. The
[downstream predictor example](../tests/downstream/Downstream/SelectedPredictor.lean)
specializes the half-tilt trajectory theorem to the predictor with lower
empirical risk at each reporting time.

| Declaration | Topic import | Implementation module | Role |
|---|---|---|---|
| `FormalSLT.AnytimeValid.wealthWeightedBet_eProcess_of_positive_factors` | `FormalSLT.Sequential` | `AnytimeValid.ComputablePredictableBettingMixture` | Exact executable finite wealth-weighted predictable strategy whose wealth equals the fixed expert mixture and is an e-process under positive-factor premises |
| `FormalSLT.AnytimeValid.countableSleepingMasterBet_eProcess` | `FormalSLT.Sequential` | `AnytimeValid.CountableSleepingPredictableBettingMixture` | Exact countable sleeping-expert master with a finite active-prefix computation, closed-form tail, and e-process guarantee |
| `FormalSLT.AnytimeValid.countableSleepingMaster_logWealth_regret_le` | `FormalSLT.Sequential` | `AnytimeValid.CountableSleepingPredictableBettingMixture` | Log-wealth competition against every active declared expert with its explicit dyadic prior cost |
| `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayes.exists_forwardPredictableStrategyPACBayes_shared_constantMean_factorized_ordinaryRisk_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardPredictableStrategyPACBayes` | Post-data model and predictable-strategy posterior PMFs with separate finite KL charges and ordinary conditional-risk semantics for shared strategies |
| `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayesCountable.exists_countableForwardPredictableStrategyPACBayes_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardPredictableStrategyPACBayesCountable` | One countable master e-process supports every predeclared predictable strategy atom, finite model posterior, and reporting time with positive exposure |
| `FormalSLT.PACBayes.ForwardPredictableStrategyPACBayesCountable.exists_countableForwardPredictableStrategyPACBayesFinitePrefixOracle_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardPredictableStrategyPACBayesCountable` | Exact path-, time-, and posterior-dependent minimization over any declared finite prefix of the countable strategy catalog |
| `FormalSLT.PACBayes.ForwardBesselPACBayesOracle.exists_growingPrefixForwardBesselPACBayesOracle_event` | `FormalSLT.PACBayes` | `PACBayes.ForwardBesselPACBayesOracle` | Observable growing-prefix geometric-tilt oracle with an ordinary unweighted conditional-mean bound, explicit LIL-order envelope, and selected width tending to zero |
| `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable.exists_countableContinuousForwardPredictableMeanBesselPACBayes_event` | `FormalSLT.PACBayes` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable` | One countable-master event over arbitrary measurable hypotheses, all eligible continuous posterior measures, reporting times, and declared tilt atoms |
| `FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle.exists_continuousGrowingPrefixForwardBesselPACBayesOracle_event` | `FormalSLT.PACBayes` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle` | Path- and time-selected continuous posteriors with exact growing-prefix tilt minimization, an observable LIL-order envelope, and conditional vanishing width |
| `FormalSLT.StochasticDynamics.exists_trajectoryGrowingPrefixForwardBesselPACBayesOracle_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.TrajectoryForwardBesselPACBayesOracle` | Finite-state prefix-dependent trajectory specialization with path-selected posterior and exact reporting-time tilt minimizer on one event |
| `FormalSLT.StochasticDynamics.exists_continuousMeasurableTrajectoryGrowingPrefixForwardBesselPACBayesOracle_event` | `FormalSLT.StochasticDynamics` | `StochasticDynamics.ContinuousMeasurableTrajectoryForwardBesselPACBayesOracle` | Arbitrary measurable state and hypothesis spaces with monitored conditional-risk semantics, continuous path-selected posteriors, and a growing-prefix oracle |

## Core definitions

| Declaration | Module | Role |
|---|---|---|
| `risk` | `Risk` | Expected loss under a measure |
| `empiricalRisk` | `Risk` | Sample average loss |
| `IsERM` | `ERM` | Predicate selecting empirical risk minimizers over a finite class |
| `genGap` | `GhostSample` | One-sided uniform generalization gap |
| `piMeasure` | `GhostSample` | IID product measure on `Fin n -> Z` |
| `empiricalRademacherComplexity` | `Rademacher.FiniteSample` | Finite-sample empirical Rademacher complexity |
| `effectiveClass` | `VC.Rademacher` | Distinct loss vectors realized on a sample |
| `binaryClassTrace` | `VC.PACBridge` | Binary label patterns realized on a sample |
| `FiniteNet` | `Covering.FiniteSubGaussianChaining` | Finite net with an explicit nearest projection |

## Finite union and budget allocation

| Declaration | Module | Bound |
|---|---|---|
| `finiteMeasureUnionBound` | `Probability.FiniteUnionBound` | Finite-index measure union bound |
| `finiteMeasureUnionBound_budget` | `Probability.FiniteUnionBound` | Supplied finite per-event budgets whose sum is bounded by a total budget |
| `finiteMeasureUnionBound_const` | `Probability.FiniteUnionBound` | Common per-event budget gives `card * β` total mass |
| `finiteMeasureUnionBound_equalBudget` | `Probability.FiniteUnionBound` | Explicit per-event budget whose finite sum is bounded by a total budget |
| `finiteMeasureUnionBound_cardInv` | `Probability.FiniteUnionBound` | Nonempty finite class with per-event budget `α / card` has union mass `≤ α` |

## Uniform-convergence probability bridges

| Declaration | Module | Bound |
|---|---|---|
| `finiteClassUniformDeviationUnionBound` | `UniformConvergence` | Pointwise finite-class bad-event tails imply a simultaneous `card * tail` bound |
| `finiteClassUniformDeviationUnionBound_cardInv` | `UniformConvergence` | Equal split of a target failure budget gives simultaneous mass `≤ δ` |
| `finiteClassTwoSidedUniformDeviationUnionBound` | `UniformConvergence` | Pointwise absolute-deviation tails imply a simultaneous finite-class bound |
| `finiteClassTwoSidedUniformDeviationUnionBound_cardInv` | `UniformConvergence` | Equal-budget absolute-deviation bridge for finite hypothesis classes |
| `finiteTimeClassUnionBound_cardInv` | `UniformConvergence` | Equal-budget union bound over a finite time horizon and finite hypothesis class |
| `finiteTimeClassTwoSidedUniformDeviationUnionBound_cardInv` | `UniformConvergence` | Finite-horizon absolute-deviation shell over all `(time, hypothesis)` pairs |
| `finiteTimeClassUnionBound_timeBudget` | `UniformConvergence` | Finite time budgets whose sum is `≤ δ`, with each time split across hypotheses |
| `finiteTimeClassTwoSidedUniformDeviationUnionBound_timeBudget` | `UniformConvergence` | Finite-horizon absolute-deviation shell with a supplied time-budget sequence |
| `finiteTimeClassTwoSidedUniformDeviationUnionBound_timeBudget_threshold` | `UniformConvergence` | Finite-horizon absolute-deviation shell with a threshold depending on `(time, hypothesis)` |
| `finiteDyadicTimeBudget` | `UniformConvergence` | Standard dyadic time-budget schedule `δ * 2^(-1-t)` |
| `finiteDyadicTimeBudget_sum_fin_le` | `UniformConvergence` | Every finite prefix of the dyadic time-budget schedule sums to at most `δ` |
| `finiteDyadicTimeBudget_tsum_le` | `UniformConvergence` | The full natural-time dyadic schedule has total budget at most `δ` |
| `countableTimeClassUnionBound_timeBudget` | `UniformConvergence` | Countable-time finite-class union shell with a supplied summable time-budget sequence |
| `countableTimeClassUnionBound_dyadicBudget` | `UniformConvergence` | Countable-time finite-class union shell using the standard dyadic schedule |
| `countableTimeClassTwoSidedUniformDeviationUnionBound_dyadicBudget_threshold` | `UniformConvergence` | Countable-time dyadic absolute-deviation shell with time-varying thresholds |
| `countableTimeClass_iUnion_eq_exists` | `UniformConvergence` | Rewrites a countable time-class indexed union as an existential event |
| `countableTimeClass_not_forall_lt_eq_exists_ge` | `UniformConvergence` | Rewrites failure of an all-times/all-hypotheses strict bound as an existential crossing event |
| `finiteTimeClassUnionBound_dyadicBudget` | `UniformConvergence` | Finite-prefix time-class union shell using the standard dyadic schedule |
| `finiteTimeClassTwoSidedUniformDeviationUnionBound_dyadicBudget` | `UniformConvergence` | Finite-prefix absolute-deviation shell using the standard dyadic schedule |
| `finiteTimeClassTwoSidedUniformDeviationUnionBound_dyadicBudget_threshold` | `UniformConvergence` | Finite-prefix dyadic absolute-deviation shell with time-varying thresholds |
| `finiteTimeClassTwoSidedUnionBoundFromOneSidedTails_dyadicBudget` | `UniformConvergence` | Finite-prefix dyadic shell from one-sided upper and lower pointwise tails |
| `empiricalAverageUpperHoeffdingTail` | `UniformConvergence` | Named `ENNReal` upper-tail budget produced by the fixed-hypothesis Hoeffding wrapper |
| `empiricalAverageLowerHoeffdingTail` | `UniformConvergence` | Named `ENNReal` lower-tail budget produced by the fixed-hypothesis Hoeffding wrapper |
| `finiteTimeClassEmpiricalAverageDeviationFromHoeffding_dyadicBudget` | `UniformConvergence` | Finite-prefix dyadic finite-class deviation bound from bounded independent empirical-average losses |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_dyadicBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper for bounded independent empirical-average losses |
| `empiricalAverageUpperHoeffdingTail_eq_lower` | `UniformConvergence` | Normalizes the upper-tail Hoeffding range expression to the lower-tail expression |
| `empiricalAverageTwoSidedHoeffdingTail` | `UniformConvergence` | Combined two-sided empirical-average Hoeffding budget |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_twoSidedTailBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using one combined two-sided Hoeffding budget |
| `empiricalAverageUniformRangeTwoSidedHoeffdingTail` | `UniformConvergence` | Uniform-range two-sided empirical-average Hoeffding budget with one denominator proxy |
| `empiricalAverageTwoSidedHoeffdingTail_le_uniformRangeTwoSidedHoeffdingTail` | `UniformConvergence` | Algebraic bridge from the concrete finite sum of squared half-ranges to the uniform range proxy |
| `empiricalAverageRangeSum_le_card_mul_uniformRange` | `UniformConvergence` | Finite-sum range envelope from a pointwise uniform range-width bound |
| `empiricalAverageRangeSum_pos_of_exists_range_pos` | `UniformConvergence` | Positive finite-sum denominator certificate from one sampled coordinate with positive range |
| `empiricalAverageTwoSidedHoeffdingTail_le_uniformRangeTwoSidedHoeffdingTail_of_rangeBound` | `UniformConvergence` | Two-sided Hoeffding tail bridge from a pointwise range-width bound and closed-form proxy |
| `empiricalAverageTwoSidedHoeffdingTail_le_uniformRangeTwoSidedHoeffdingTail_of_rangeBound_of_exists_range_pos` | `UniformConvergence` | Two-sided Hoeffding tail bridge using pointwise range width and an explicit nondegenerate sample coordinate |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_uniformRangeBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using one uniform range proxy and dyadic time budgets |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_uniformRangeBudget_of_rangeBound` | `UniformConvergence` | Shared-sample finite-prefix wrapper with pointwise uniform range width and one closed-form proxy |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_uniformRangeBudget_of_rangeBound_of_exists_range_pos` | `UniformConvergence` | Shared-sample finite-prefix wrapper with pointwise uniform range width and nondegenerate sample-coordinate certificates |
| `empiricalAverageUniformRangeTwoSidedHoeffdingSampleSizeTail` | `UniformConvergence` | Displayed two-sided Hoeffding budget `2 * exp(-2 * sampleSize * ε^2 / R^2)` |
| `empiricalAverageUniformRangeTwoSidedHoeffdingTail_eq_sampleSizeTail` | `UniformConvergence` | Algebraic identification between the range-proxy budget and the sample-size display |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_sampleSize` | `UniformConvergence` | Shared-sample finite-prefix wrapper using the displayed sample-size Hoeffding budget |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_sampleSize_threshold` | `UniformConvergence` | Shared-sample finite-prefix wrapper using a displayed sample-size Hoeffding budget and time-varying thresholds |
| `empiricalAverageUniformRangeTwoSidedHoeffdingSampleSizeTail_le_of_logBudget` | `UniformConvergence` | Real log-budget condition implies the displayed Hoeffding tail fits a target budget |
| `empiricalAverageUniformRangeTwoSidedHoeffdingSampleSizeTail_le_of_explicitRadius` | `UniformConvergence` | Unit-range displayed Hoeffding tail is bounded at the inverted square-root confidence radius |
| `empiricalAverageUniformRangeTwoSidedHoeffdingSampleSizeTail_le_of_sampleSize_ge` | `UniformConvergence` | Explicit sample-size lower bound implies the displayed Hoeffding tail fits a target budget |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_sampleSize_from_logBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using real log budgets below the dyadic ENNReal budget split |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_sampleSize_ge` | `UniformConvergence` | Shared-sample finite-prefix wrapper using explicit sample-size lower bounds and real budgets |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_sampleSize_dyadicRealBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using explicit sample-size lower bounds and the concrete dyadic real budget `δ * 2^(-1-t) / card(H)` |
| `finiteDyadicRealBudget_classBudget_ofReal` | `UniformConvergence` | Concrete real dyadic class budget maps exactly to the `ENNReal` dyadic time/class split |
| `empiricalAverageUniformRangeSampleSize_ge_of_sqrtBudget_le` | `UniformConvergence` | Algebraic bridge from a square-root radius condition to the displayed sample-size lower bound |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_epsilonOfSampleSize_dyadicRealBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using a radius-style condition and the concrete dyadic real budget |
| `finiteDyadicRealBudget_horizon_le_time` | `UniformConvergence` | Finite-horizon dyadic real-budget monotonicity: the horizon budget is no larger than any prefix time budget |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_horizonUniformRadius_dyadicRealBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using one horizon-level radius condition |
| `finiteDyadicRealBudget_horizon_logBudget_eq_closedForm` | `UniformConvergence` | Closed-form rewrite of the finite-horizon dyadic log-budget term |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_closedFormHorizonRadius_dyadicRealBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using a closed-form horizon/class/budget radius |
| `finiteTimeClassSharedSampleEmpiricalAverageDeviationFromHoeffding_closedFormHorizonSampleSize_dyadicRealBudget` | `UniformConvergence` | Shared-sample finite-prefix wrapper using a closed-form horizon/class/budget sample-size condition |
| `finitePrefixFiniteClassDeviationFromHoeffding_closedForm` | `UniformConvergence` | Route-facing finite-prefix finite-class Hoeffding deviation theorem with the closed-form sample-size condition |
| `finitePrefixFiniteClassDeviationFromHoeffding_closedForm_cardSample` | `UniformConvergence` | Route-facing finite-prefix finite-class Hoeffding theorem with denominator written directly as `(s.card : ℝ)` |
| `finitePrefixFiniteClassDeviationFromHoeffding_closedForm_unitRange` | `UniformConvergence` | Route-facing unit-range finite-prefix finite-class Hoeffding theorem with compact `log(card/time/budget) / (2 * ε^2)` sample-size condition |
| `finitePrefixFiniteClassDeviationFromHoeffding_unitRange_radius` | `UniformConvergence` | Route-facing unit-range finite-prefix finite-class Hoeffding theorem in confidence-radius form |
| `finitePrefixFiniteClassDeviationFromHoeffding_unitRange_explicitRadius` | `UniformConvergence` | Route-facing unit-range finite-prefix finite-class Hoeffding theorem with the confidence radius written directly in the deviation event |
| `finitePrefixFiniteClassDeviationFromHoeffding_unitRange_explicitRadius_nonemptySample` | `UniformConvergence` | Route-facing explicit-radius theorem with radius positivity discharged by nonempty sample and strict finite-prefix budget assumptions |
| `finitePrefixFiniteClassDeviationFromHoeffding_zeroOneRange_explicitRadius` | `UniformConvergence` | Route-facing explicit-radius theorem for losses bounded in `[0,1]`, removing caller-supplied lower and upper range functions and discharging the negative-integral identity internally |
| `finitePrefixFiniteClassDeviationFromHoeffding_zeroOneRange_timeVaryingRadius` | `UniformConvergence` | Finite-prefix time-varying dyadic-radius event from supplied pointwise tails and checked dyadic budget conversion |
| `finitePrefixFiniteClassDeviationFromHoeffding_zeroOneRange_timeVaryingRadius_fromHoeffding` | `UniformConvergence` | Finite-prefix time-varying dyadic-radius theorem for `[0,1]` losses with the pointwise tails discharged from Hoeffding |
| `zeroOneDyadicFiniteClassConfidenceRadius` | `UniformConvergence` | Named dyadic confidence radius for `[0,1]` finite-class empirical-average deviations |
| `zeroOneDyadicFiniteClassConfidenceRadius_le_of_sampleSize_ge` | `UniformConvergence` | Sample-size lower bound implies the named dyadic confidence radius is at most a target `ε` |
| `anytimeFiniteClassDeviationFromHoeffding_zeroOneRange_timeVaryingRadius_fromHoeffding` | `UniformConvergence` | Countable-time finite-class Hoeffding theorem for `[0,1]` losses with dyadic per-time radii |
| `anytimeFiniteClassDeviationFromHoeffding_zeroOneRange_timeVaryingRadius_exists_fromHoeffding` | `UniformConvergence` | Existential-event version of the countable-time finite-class Hoeffding theorem |
| `anytimeFiniteClassDeviationFromHoeffding_zeroOneRange_namedRadius_exists_fromHoeffding` | `UniformConvergence` | Existential-event anytime theorem using the named dyadic confidence radius |
| `finiteClassConfidenceSequenceFailureEvent` | `UniformConvergence` | Named failure event for the `[0,1]` finite-class dyadic confidence sequence |
| `FiniteClassConfidenceSequence` | `UniformConvergence` | Bundled assumptions for the `[0,1]` finite-class dyadic confidence sequence |
| `anytimeFiniteClassDeviationFromHoeffding_zeroOneRange_confidenceSequence_fromHoeffding` | `UniformConvergence` | Confidence-sequence failure-probability theorem for all natural times and finite hypotheses |
| `FiniteClassConfidenceSequence.failure_probability_le` | `UniformConvergence` | Bundled API theorem bounding the named confidence-sequence failure event |

## Rademacher and VC spine

| Declaration | Module | Bound |
|---|---|---|
| `expected_genGap_le_two_expected_empiricalRademacherComplexity` | `Rademacher.Symmetrization` | `E[genGap] <= 2 * E[Rad]` |
| `genGap_tail_bound_azuma_explicit` | `Azuma.GenGapTail` | `P(genGap - E[genGap] >= ε) <= exp(-ε² n / (8B²))` |
| `hasBoundedDifferences_tail_sharp` | `Azuma.GenGapTail` | `P(f - E[f] >= ε) <= exp(-2ε² / sum_k c_k²)` |
| `genGap_tail_bound_sharp_explicit` | `Azuma.GenGapTail` | `P(genGap - E[genGap] >= ε) <= exp(-ε² n / (2B²))` |
| `mcdiarmid_of_hasBoundedDifferences_sharp` | `Concentration.SharpMcDiarmid` | Public wrapper for the sharp product bounded-differences tail |
| `mcdiarmid_of_hasBoundedDifferences_sharp_lower` | `Concentration.SharpMcDiarmid` | Lower-tail wrapper obtained from the upper tail applied to `-f` |
| `mcdiarmid_twoSided_of_hasBoundedDifferences_sharp` | `Concentration.SharpMcDiarmid` | Two-sided homogeneous product bounded-differences tail `P(\|f - E[f]\| >= ε) <= 2 exp(-2ε² / sum_k c_k²)` |
| `mcdiarmid_of_hasBoundedDifferences_sharp_hetero` | `Concentration.HeterogeneousMcDiarmid` | Heterogeneous-law product upper tail with the sharp McDiarmid exponent |
| `mcdiarmid_of_hasBoundedDifferences_sharp_hetero_lower` | `Concentration.HeterogeneousMcDiarmid` | Heterogeneous-law product lower tail with the sharp McDiarmid exponent |
| `mcdiarmid_twoSided_of_hasBoundedDifferences_sharp_hetero` | `Concentration.HeterogeneousMcDiarmid` | Two-sided heterogeneous-law product tail `P(\|f - E[f]\| >= ε) <= 2 exp(-2ε² / sum_k c_k²)` |
| `mcdiarmid_of_hasBoundedDifferences_sharp_of_hetero` | `Concentration.HeterogeneousMcDiarmid` | Homogeneous recovery from the heterogeneous product theorem by taking a constant law family |
| `massart_finite_class` | `Rademacher.Massart` | `Rad(H,S) <= B * sqrt(2 * log card(H) / n)` |
| `genGap_highProb_rademacher` | `Rademacher.HighProbability` | `P(genGap >= 2 * E[Rad] + ε) <= exp(-ε² n / (2B²))` |
| `genGap_highProb_finiteClass` | `Rademacher.FiniteClassHighProb` | Massart plus sharp high-probability Rademacher |
| `uniformDeviation_highProb_finiteClass` | `Rademacher.UniformDeviation` | Two-sided finite-class uniform deviation with sharp one-sided tails |
| `sauerShelah_polynomial_bound` | `VC.SauerShelah` | `sum_{k<=d} C(n,k) <= (en/d)^d` |
| `empiricalRademacherComplexity_le_massart_effective` | `VC.Rademacher` | Effective-class Massart bound |
| `vcRademacher_pointwise` | `VC.SampleComplexity` | Pointwise effective-growth bound `Rad <= B * sqrt(2d * log(en/d) / n)` |
| `genGap_highProb_vcClass` | `VC.SampleComplexity` | Effective-growth one-sided genGap tail with sharp exponent |
| `uniformDeviation_highProb_vcClass` | `VC.SampleComplexity` | Effective-growth two-sided uniform deviation with sharp one-sided tails |
| `vc_erm_excessRisk_tail` | `VC.SampleComplexity` | Effective-growth ERM excess-risk tail with sharp concentration term |
| `vc_erm_sample_complexity` | `VC.SampleComplexity` | Closed-form effective-growth ERM sample-complexity theorem with explicit `72 * B^2` constant |
| `effectiveClass_zeroOneLoss_card_eq_binaryClassTrace` | `VC.BinaryVCBridge` | Effective 0-1 loss patterns equal binary traces |
| `effectiveClass_zeroOneLoss_card_le_sauerShelah` | `VC.BinaryVCBridge` | Binary VC Sauer-Shelah corollary |

## Contraction and linear predictors

| Declaration | Module | Bound |
|---|---|---|
| `one_step_contraction` | `Rademacher.Contraction` | One coordinate replacement step for the finite contraction proof |
| `contraction_1lip` | `Rademacher.Contraction` | Finite-sample scalar contraction for 1-Lipschitz transforms |
| `contraction_empirical` | `Rademacher.Contraction` | Empirical Rademacher wrapper for 1-Lipschitz transforms |
| `empiricalRademacherComplexity_contraction_lipschitz` | `Rademacher.Contraction` | `Rad_S(φ ∘ F) <= L * Rad_S(F)` for finite scalar classes |
| `linearPredictor_rademacher_finiteDim` | `Rademacher.LinearPredictor` | `Rad <= R * n⁻¹ * sqrt(sum k, ||z k||²)` |
| `linearPredictor_rademacher_uniform_finiteDim` | `Rademacher.LinearPredictor` | `||z k|| <= B` implies `Rad <= R * B / sqrt n` |

## Covering and finite chaining

| Declaration | Module | Bound |
|---|---|---|
| `rademacher_covering_bound` | `Covering.Rademacher` | `Rad(F) <= ε + Rad(N_ε)` |
| `rademacher_covering_massart` | `Covering.Rademacher` | Covering plus Massart |
| `rademacher_two_step_chaining` | `Covering.DudleyChaining` | Two-scale finite chaining bound |
| `finite_expectedSup_le_of_mgf_log` | `Covering.FiniteSubGaussianChaining` | MGF control gives finite expected-sup entropy budget |
| `finite_expectedSup_le_of_subGaussian_mgf_sqrt` | `Covering.FiniteSubGaussianChaining` | Optimized finite sub-Gaussian max bound |
| `FormalSLT.Covering.FiniteSubGaussianChaining.finite_chaining_expectation_bound` | `Covering.FiniteSubGaussianChaining` | Finite multiscale chaining decomposition in expectation |
| `FormalSLT.Covering.FiniteSubGaussianChaining.finite_projected_chaining_expectation_bound` | `Covering.FiniteSubGaussianChaining` | Finite projected-supremum chaining without an identity terminal projection |
| `finite_chaining_expectation_bound_of_radius_sqrt` | `Covering.FiniteSubGaussianChaining` | Radius-bounded finite chaining with square-root entropy budgets |
| `finite_chaining_expectation_bound_of_net_sequence_pairs_sqrt` | `Covering.FiniteSubGaussianChaining` | Projection-pair entropy version for finite net sequences |
| `finite_chaining_expectation_bound_of_net_sequence_coveringNumbers_sqrt` | `Covering.FiniteSubGaussianChaining` | Covering-number version for finite net sequences |
| `finite_projected_chaining_expectation_bound_of_net_sequence_coveringNumbers_sqrt` | `Covering.FiniteSubGaussianChaining` | Projected finite-net chaining bound with covering-number entropy budgets |
| `FiniteNet.ProjectedIndex` | `Covering.FiniteSubGaussianChaining` | Finite image of a net projection, used to avoid a finite ambient index assumption |
| `finite_projectedNet_chaining_expectation_bound_of_net_sequence_coveringNumbers_sqrt` | `Covering.FiniteSubGaussianChaining` | Projected finite-net-image chaining bound without `[Fintype T]` |
| `FiniteDyadicDudleyInstance` | `Covering.FiniteSubGaussianChaining` | Packaged reusable finite dyadic Dudley instance: net sequence, coarse budget, variance positivity, and coarse projected-supremum bound |
| `FiniteDyadicDudleyInstance.SupremumAdapter` | `Covering.FiniteSubGaussianChaining` | Optional supplied-supremum adapter to a terminal projected finite-net supremum plus explicit terminal error |
| `FiniteDyadicDudleyInstance.projected_dudley_bound` | `Covering.FiniteSubGaussianChaining` | Projected finite-net Dudley bound from a packaged finite dyadic Dudley instance |
| `FiniteDyadicDudleyInstance.suppliedSup_dudley_bound` | `Covering.FiniteSubGaussianChaining` | Supplied-supremum finite Dudley bound from a packaged instance and adapter |
| `finite_dudley_entropy_sum_projection_pairs` | `Covering.FiniteSubGaussianChaining` | Finite Dudley-style entropy sum over projection-pair families |
| `finite_dudley_entropy_sum_coveringNumbers` | `Covering.FiniteSubGaussianChaining` | Finite Dudley-style entropy sum with covering-number products |
| `finite_dudley_entropy_sum_projection_pairs_geometric_radius` | `Covering.FiniteSubGaussianChaining` | Dyadic/geometric radius schedule for projection pairs |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_radius` | `Covering.FiniteSubGaussianChaining` | Dyadic/geometric radius schedule for covering numbers |
| `finite_dudley_entropy_sum_projection_pairs_geometric_entropy_budget` | `Covering.FiniteSubGaussianChaining` | Per-scale entropy-budget wrapper for projection pairs |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_entropy_budget` | `Covering.FiniteSubGaussianChaining` | Per-scale entropy-budget wrapper for covering numbers |
| `finite_dudley_entropy_sum_projection_pairs_geometric_uniform_entropy` | `Covering.FiniteSubGaussianChaining` | Uniform entropy cap collapses the dyadic sum to a `2 * radiusScale` budget for projection pairs |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_uniform_entropy` | `Covering.FiniteSubGaussianChaining` | Uniform entropy cap collapses the dyadic covering-number sum to a `2 * radiusScale` budget |
| `finite_dudley_entropy_sum_projection_pairs_geometric_annulus_budget` | `Covering.FiniteSubGaussianChaining` | Finite dyadic annulus-budget bridge for projection pairs |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_annulus_budget` | `Covering.FiniteSubGaussianChaining` | Finite dyadic annulus-budget bridge for covering numbers |
| `finite_dudley_entropy_sum_projection_pairs_geometric_integral_budget` | `Covering.FiniteSubGaussianChaining` | Finite dyadic entropy-integral budget for projection pairs |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_integral_budget` | `Covering.FiniteSubGaussianChaining` | Finite dyadic entropy-integral budget for covering numbers |
| `finiteDyadicEntropyAtRadiusUpperSum` | `Covering.FiniteSubGaussianChaining` | Finite dyadic entropy-at-radius upper sum sampled at lower annulus endpoints |
| `finiteDyadicEntropyIntegralBudget_one_const` | `Covering.FiniteSubGaussianChaining` | One-step dyadic entropy budget for a constant entropy envelope |
| `finiteDyadicEntropyIntegralBudget_le_entropyAtRadiusUpperSum` | `Covering.FiniteSubGaussianChaining` | Finite dyadic budget comparison to an entropy-at-radius upper sum |
| `finitePrefixSupEnvelope_const` | `Covering.FiniteSubGaussianChaining` | Constant scale budgets remain constant under the finite prefix-sup envelope |
| `finitePrefixSupEnvelope_eq_self_of_monotone` | `Covering.FiniteSubGaussianChaining` | Monotone scale budgets equal their finite prefix-sup envelope |
| `finite_dudley_entropy_sum_coveringNumbers_geometric_integral_budget_prefix_envelope` | `Covering.FiniteSubGaussianChaining` | Finite covering-count wrapper with a monotone prefix-sup entropy envelope |
| `finite_projected_dudley_entropy_sum_coveringNumbers_geometric_integral_budget_prefix_envelope` | `Covering.FiniteSubGaussianChaining` | Projected finite Dudley wrapper with a monotone prefix-sup entropy envelope |
| `finite_projectedNet_dudley_entropy_sum_coveringNumbers_geometric_integral_budget_prefix_envelope` | `Covering.FiniteSubGaussianChaining` | Projected finite-net-image Dudley wrapper without `[Fintype T]` |
| `finite_projectedNet_dudley_entropy_sum_coveringNumbers_geometric_entropy_integral_comparison` | `Covering.FiniteSubGaussianChaining` | Projected finite-net Dudley wrapper compared to a supplied finite entropy-at-radius integral budget |
| `shiftedDyadicIntervalIntegralSum_eq_truncatedIntervalIntegral` | `Covering.FiniteSubGaussianChaining` | Shifted finite dyadic annulus integrals compose into one truncated interval integral |
| `finiteDyadicEntropyAtRadiusUpperSum_le_two_mul_truncatedIntervalIntegral` | `Covering.FiniteSubGaussianChaining` | Finite entropy-at-radius upper sum dominated by a single truncated interval integral |
| `finite_projectedNet_dudley_entropy_sum_coveringNumbers_geometric_entropy_truncatedIntervalIntegral_comparison` | `Covering.FiniteSubGaussianChaining` | Projected finite-net Dudley wrapper with a truncated interval-integral entropy budget |
| `finiteExpectation_supFunctional_le_projected_add_terminalError` | `Covering.FiniteSubGaussianChaining` | Finite expectation adapter from a supplied supremum functional to a projected finite-supremum surrogate |
| `finiteSup_skeleton_le_projectedSup_add_terminalError` | `Covering.FiniteSubGaussianChaining` | Finite skeleton supremum controlled by terminal projected finite-net supremum plus explicit error |
| `finiteExpectation_supFunctional_le_projected_add_skeleton_terminalError` | `Covering.FiniteSubGaussianChaining` | Expected supplied supremum controlled through explicit finite-skeleton and terminal-projection errors |
| `terminalApprox_of_pathwise_modulus` | `Covering.FiniteSubGaussianChaining` | Terminal net radius plus pathwise modulus discharges the terminal-projection approximation hypothesis |
| `terminalApprox_of_pathwise_modulus_radiusBound` | `Covering.FiniteSubGaussianChaining` | Radius-bound variant of terminal pathwise-modulus approximation |
| `finiteSup_le_skeletonSup_add_of_pointwise_approx` | `Covering.FiniteSubGaussianChaining` | Finite ambient supremum controlled by a finite skeleton under pointwise approximation |
| `supFunctional_le_skeletonSup_add_of_witnessed_pointwise_approx` | `Covering.FiniteSubGaussianChaining` | Supplied supremum functional controlled by an approximate witness and finite skeleton selector |
| `finite_supFunctional_dudley_entropy_sum_coveringNumbers_geometric_entropy_truncatedIntervalIntegral_comparison` | `Covering.FiniteSubGaussianChaining` | Boundary-layer finite Dudley wrapper for a supplied supremum functional plus terminal error |
| `finite_separableSupFunctional_dudley_entropy_sum_coveringNumbers_geometric_entropy_truncatedIntervalIntegral_comparison` | `Covering.FiniteSubGaussianChaining` | Boundary-layer finite Dudley wrapper with explicit finite-skeleton and terminal-projection hypotheses |
| `finiteMetricCoverOfTotallyBoundedUniv` | `Covering.TotalBoundedDudley` | Totally bounded metric spaces admit finite covers at every positive real radius |
| `finiteNetOfTotallyBoundedUniv` | `Covering.TotalBoundedDudley` | Extracts the repo's bundled finite-net record from total boundedness |
| `dyadicChainingFiniteNetOfTotallyBoundedUniv_pair_radius_le` | `Covering.TotalBoundedDudley` | Dyadic total-bounded net schedule satisfies the adjacent-radius budget used by finite chaining |
| `dyadicChainingFiniteNetSequenceOfTotallyBounded` | `Covering.TotalBoundedDudley` | Packages the total-bounded dyadic net schedule as a `FiniteDyadicNetSequence` under global projection-pair hypotheses |
| `finiteDyadicDudleyInstanceOfTotallyBounded` | `Covering.TotalBoundedDudley` | Packages the total-bounded dyadic net schedule as a `FiniteDyadicDudleyInstance` when global coarse-budget and projection-pair hypotheses are available |
| `finite_projectedNet_dudley_entropy_sum_totalBounded_dyadic_coveringNumbers` | `Covering.TotalBoundedDudley` | Total-bounded dyadic wrapper over the terminal projected finite-net image, without `[Fintype T]` |
| `finite_projectedNet_dudley_entropy_sum_totalBounded_dyadic_entropy_integral_comparison` | `Covering.TotalBoundedDudley` | Total-bounded projected finite-net wrapper compared to a supplied finite entropy-at-radius integral budget |
| `finite_projectedNet_dudley_entropy_sum_totalBounded_dyadic_entropy_truncatedIntervalIntegral_comparison` | `Covering.TotalBoundedDudley` | Total-bounded projected finite-net wrapper with one truncated interval-integral entropy budget |
| `finite_supFunctional_dudley_totalBounded_dyadic_entropy_truncatedIntervalIntegral_comparison` | `Covering.TotalBoundedDudley` | Total-bounded boundary wrapper for a supplied supremum functional under explicit terminal approximation |
| `finite_separableSupFunctional_dudley_totalBounded_dyadic_entropy_truncatedIntervalIntegral_comparison` | `Covering.TotalBoundedDudley` | Total-bounded boundary wrapper with explicit finite-skeleton/dense-net and terminal-projection assumptions |
| `finite_witnessedSup_modulus_dudley_totalBounded_dyadic_entropy_truncatedIntervalIntegral_comparison` | `Covering.TotalBoundedDudley` | Total-bounded Dudley boundary wrapper using approximate witnesses, finite skeleton selectors, and pathwise modulus |
| `EpsilonizedSupremumBoundaryChoice` | `Covering.TotalBoundedDudley` | Finite skeleton and terminal-scale certificate for an epsilonized Dudley boundary step |
| `finite_epsilonizedSup_modulus_dudley_totalBounded_dyadic_entropy_truncatedIntervalIntegral_comparison` | `Covering.TotalBoundedDudley` | For every positive error budget, a finite skeleton/terminal-scale certificate yields a Dudley bound with `+ eta` |
| `skeletonApprox_of_finiteCover_pathwiseModulus` | `Covering.TotalBoundedDudley` | Finite-cover radius plus pathwise modulus gives the finite-skeleton approximation hypothesis |
| `FiniteCoverSupremumBoundaryChoice` | `Covering.TotalBoundedDudley` | Finite-cover/pathwise-modulus certificate for the epsilonized Dudley boundary step |
| `finite_epsilonizedSup_dudley_totalBounded_of_finiteCoverSupremumBoundaryChoice` | `Covering.TotalBoundedDudley` | Epsilonized total-bounded Dudley wrapper from finite-cover and pathwise-modulus certificates |
| `finite_projected_dudley_entropy_sum_totalBounded_dyadic_coveringNumbers` | `Covering.TotalBoundedDudley` | Total-bounded dyadic wrapper for the terminal projected supremum, without an identity terminal net |
| `finite_dudley_entropy_sum_totalBounded_dyadic_coveringNumbers` | `Covering.TotalBoundedDudley` | Finite-terminal total-bounded dyadic wrapper composed with the finite Dudley entropy-budget theorem |
| `totalBoundedCoveringNumberAtRadius` | `Covering.TotalBoundedDudleyCovering` | Half-open real-radius selected-cover-count staircase for the total-bounded dyadic net schedule |
| `totalBoundedCoveringNumberAtRadius_dyadic` | `Covering.TotalBoundedDudleyCovering` | The staircase samples the monotone prefix envelope of selected adjacent dyadic cover-count products at dyadic radii |
| `totalBoundedCoveringNumberAtRadiusENat_ne_top` | `Covering.TotalBoundedDudleyCovering` | The selected-cover-count staircase has a finite `ℕ∞` surface |
| `totalBoundedCoveringEntropyAtRadius_guarded` | `Covering.TotalBoundedDudleyCovering` | The induced entropy staircase satisfies the guarded closed-annulus condition |
| `totalBoundedCoveringEntropy_dominates_dyadicEnvelope_sample` | `Covering.TotalBoundedDudleyCovering` | Dyadic samples dominate the finite entropy prefix envelope used by total-bounded finite wrappers |
| `unitInterval_totalBoundedCoveringNumber_sample_positive` | `Covering.TotalBoundedDudleyCovering` | Concrete non-vacuity witness for the generic selected-cover-count surface on the unit interval |
| `minimalMetricCoveringNumber` | `Covering.TotalBoundedMinimalCovering` | Genuine minimal finite metric covering number for a nonempty totally bounded metric index space |
| `minimalMetricCoveringNumber_spec` | `Covering.TotalBoundedMinimalCovering` | The genuine minimal covering number is realized by a finite metric cover |
| `minimalMetricCoveringNumber_le_of_metricCoverCardinalityLe` | `Covering.TotalBoundedMinimalCovering` | Any finite metric cover with at most `n` centers bounds the genuine minimal covering number by `n` |
| `minimalMetricCoveringNumber_pos` | `Covering.TotalBoundedMinimalCovering` | Nonempty totally bounded spaces have positive genuine minimal covering number at positive radius |
| `minimalMetricCoverOfTotallyBoundedUniv` | `Covering.TotalBoundedMinimalCovering` | Chooses a cardinal-minimal finite metric cover from the genuine minimal covering-number witness |
| `minimalMetricCoverOfTotallyBoundedUniv_card_eq` | `Covering.TotalBoundedMinimalCovering` | The chosen finite metric cover has cardinality exactly equal to the genuine minimal covering number |
| `minimalMetricCoverOfTotallyBoundedUniv_card_minimal` | `Covering.TotalBoundedMinimalCovering` | Every finite metric cover has at least as many centers as the chosen minimal cover |
| `minimalFiniteNetOfTotallyBoundedUniv_coveringNumber_eq` | `Covering.TotalBoundedMinimalCovering` | The bundled finite net built from the minimal cover has covering count equal to the genuine minimal covering number |
| `minimalDyadicChainingFiniteNetOfTotallyBoundedUniv_coveringNumber_eq` | `Covering.TotalBoundedMinimalCovering` | The dyadic minimal-net schedule has genuine minimal covering count at each sampled radius |
| `minimalMetricCoveringNumber_le_dyadicSelectedCoveringNumber` | `Covering.TotalBoundedMinimalCovering` | The genuine minimal covering number is bounded by each selected dyadic finite-net count |
| `minimalMetricCoveringNumber_le_totalBoundedDyadicCoverCountEnvelope` | `Covering.TotalBoundedMinimalCovering` | The selected dyadic envelope dominates the genuine minimal covering number at sampled dyadic net radii |
| `unitInterval_minimalMetricCoveringNumber_sample_positive` | `Covering.TotalBoundedMinimalCovering` | Concrete non-vacuity witness for the genuine minimal covering number on the unit interval |
| `unitInterval_minimalMetricCoverOfTotallyBoundedUniv_sample_card_positive` | `Covering.TotalBoundedMinimalCovering` | Concrete non-vacuity witness for the chosen minimal finite cover on the unit interval |
| `totalBoundedSelectedCoverCount_dyadicProfileBound_of_boundaryChoice` | `Covering.TotalBoundedDudleySelectedCapstone` | Boundary certificates give the guarded dyadic upper-sum input for the selected-cover-count entropy profile |
| `continuous_dudley_entropy_integral_iSup_totalBounded_selectedCoverCountEnvelope_not_minimalCoveringNumber` | `Covering.TotalBoundedDudleySelectedCapstone` | Generic totally bounded continuous Dudley capstone with the selected-cover-count envelope integrand, not genuine minimal covering number |
| `unitInterval_totalBoundedSelectedCoverCountEnvelope_sample_positive` | `Covering.TotalBoundedDudleySelectedCapstone` | Unit-interval non-vacuity witness for the selected-cover-count envelope surface |
| `minimalDyadicChainingCoverCount_eq_minimalMetricCoveringNumber_mul` | `Covering.TotalBoundedDudleyMinimalCapstone` | Adjacent cardinal-minimal dyadic cover count equals the product of genuine minimal covering numbers at the sampled radii |
| `minimalDyadicCoverCountEntropyAtRadius_guarded` | `Covering.TotalBoundedDudleyMinimalCapstone` | Cardinal-minimal dyadic adjacent-product entropy staircase satisfies the guarded closed-annulus condition |
| `finite_projectedNet_dudley_entropy_sum_totalBounded_minimalDyadic_entropy_integral_comparison_nonempty` | `Covering.TotalBoundedDudleyMinimalCapstone` | Projected finite-chain Dudley wrapper threaded through the cardinal-minimal dyadic net schedule |
| `totalBoundedMinimalDyadicCoverCount_dyadicProfileBound_of_boundaryChoice` | `Covering.TotalBoundedDudleyMinimalCapstone` | Minimal-schedule boundary certificates give the guarded dyadic upper-sum input |
| `continuous_dudley_entropy_integral_iSup_totalBounded_minimalDyadicCoverCountEnvelope` | `Covering.TotalBoundedDudleyMinimalCapstone` | Generic totally bounded continuous Dudley capstone with the cardinal-minimal dyadic adjacent-product envelope |
| `unitInterval_minimalDyadicCoverCountEnvelope_sample_positive` | `Covering.TotalBoundedDudleyMinimalCapstone` | Unit-interval non-vacuity witness for the cardinal-minimal dyadic cover-count envelope |
| `minimalMetricCoveringNumber_antitone` | `Covering.TotalBoundedDudleyMinimalShift` | Genuine minimal covering numbers are antitone in the positive radius |
| `minimalDyadicChainingCoverCount_le_next_minimalMetricCoveringNumber_sq` | `Covering.TotalBoundedDudleyMinimalShift` | Adjacent cardinal-minimal dyadic cover products are bounded by the next smaller-radius minimal covering number squared |
| `minimalDyadicChainingCoverCount_entropy_le_sqrt_two_mul_next_minimalMetricCoveringEntropy` | `Covering.TotalBoundedDudleyMinimalShift` | Adjacent-product entropy is bounded by `sqrt 2` times one shifted minimal-cover entropy |
| `minimalDyadicChainingCoverCountEntropy_dominates_shiftedMinimalEntropy_sample` | `Covering.TotalBoundedDudleyMinimalShift` | The shifted one-radius minimal-cover entropy dominates the finite prefix-envelope sample |
| `finiteDyadicEntropyAtRadiusUpperSum_shifted_div_four_le_eight_mul_full_integral` | `Covering.TotalBoundedDudleyMinimalShift` | Finite shifted dyadic upper sums are bounded by the pure entropy integral with explicit shift constants |
| `continuous_dudley_entropy_integral_iSup_totalBounded_minimalMetricCoveringNumber_shifted` | `Covering.TotalBoundedDudleyMinimalShift` | Generic totally bounded continuous Dudley capstone with pure genuine minimal-cover entropy in the conclusion, paid by shifted boundary certificates and constants |
| `unitInterval_shiftedMinimalMetricCoveringEntropy_sample_nonneg` | `Covering.TotalBoundedDudleyMinimalShift` | Unit-interval non-vacuity witness for the shifted minimal-cover entropy profile |

## Arbitrary-measure one-scale entropy

| Declaration | Module | Role |
|---|---|---|
| `MeasureSubGaussianProcess` | `Covering.MeasureDudley` | Arbitrary-measure sub-Gaussian process interface with explicit evaluation measurability and increment/exponential integrability |
| `integral_finiteSup_le_of_subGaussian_mgf_sqrt_nonempty` | `Covering.MeasureDudley` | Optimized Bochner-integral finite-maximum bound, including singleton families |
| `MeasureSubGaussianProcess.integral_incrementFamilySup_le_radius_sqrt_nonempty` | `Covering.MeasureDudley` | One-scale square-root entropy bound for an arbitrary finite increment family |
| `MeasureSubGaussianProcess.integral_projectionPairSup_le_coveringNumber_sqrt` | `Covering.MeasureDudley` | Arbitrary-measure projection-pair bound derived from two finite nets and their chosen cardinalities, without `MeasureChainingBudget` |
| `integral_boolProjectionPairSup_eq_half` | `Covering.MeasureDudley` | Nonzero Boolean witness: the one-point-to-full-net projection-pair maximum has exact mean `1/2` |

## Two-point Dudley example

| Declaration | Module | Role |
|---|---|---|
| `TwoPoint` | `Covering.TwoPointDudley` | The two-point discrete metric index type |
| `twoPointDist_nonneg` | `Covering.TwoPointDudley` | The two-point discrete metric is nonnegative |
| `twoPointDist_symm` | `Covering.TwoPointDudley` | The two-point discrete metric is symmetric |
| `twoPointDist_triangle` | `Covering.TwoPointDudley` | The two-point discrete metric satisfies the triangle inequality |
| `twoPoint_rademacher_mgf_bound` | `Covering.TwoPointDudley` | One-coordinate Rademacher process increments satisfy the sub-Gaussian MGF bound |
| `twoPointRademacherProcess` | `Covering.TwoPointDudley` | The two-point Rademacher process packaged as a finite sub-Gaussian process |
| `twoPointDyadicNet` | `Covering.TwoPointDudley` | Full two-point finite net with dyadic positive radius |
| `twoPointDyadicNet_radius_geometric` | `Covering.TwoPointDudley` | Adjacent two-point dyadic radii satisfy the geometric chaining budget |
| `twoPointDyadicNet_pair_card_gt_one` | `Covering.TwoPointDudley` | Adjacent two-point projection-pair families are nontrivial |
| `twoPointDyadicNet_coverCount_le` | `Covering.TwoPointDudley` | Adjacent two-point covering-number products are bounded by the constant cover-count envelope |
| `twoPointDyadicNetSequence` | `Covering.TwoPointDudley` | A second concrete `FiniteDyadicNetSequence` instantiation, independent of `[0,1]` |
| `twoPointDudleyInstance` | `Covering.TwoPointDudley` | Packaged finite dyadic Dudley instance for the two-point Rademacher process |
| `twoPointRademacher_projected_dudley_m_bound` | `Covering.TwoPointDudley` | Arbitrary finite-horizon projected Dudley bound routed through the packaged finite dyadic Dudley API |
| `twoPointRademacherSup_le_projectedSup` | `Covering.TwoPointDudley` | Terminal projected-net adapter for the two-point supplied supremum |
| `twoPointRademacherSupAdapter` | `Covering.TwoPointDudley` | Supplied-supremum adapter for the two-point packaged Dudley instance |
| `twoPointRademacherSup_dudley_m_bound` | `Covering.TwoPointDudley` | Supplied-supremum finite Dudley bound routed through the packaged finite dyadic Dudley API |

## Finite discrete Dudley family

| Declaration | Module | Role |
|---|---|---|
| `finDiscreteDist` | `Covering.FiniteDiscreteDudley` | Discrete metric on `Fin n` |
| `finDiscreteDist_nonneg` | `Covering.FiniteDiscreteDudley` | The finite discrete metric is nonnegative |
| `finDiscreteDist_symm` | `Covering.FiniteDiscreteDudley` | The finite discrete metric is symmetric |
| `finDiscreteDist_triangle` | `Covering.FiniteDiscreteDudley` | The finite discrete metric satisfies the triangle inequality |
| `finDiscreteRademacherValue` | `Covering.FiniteDiscreteDudley` | One-coordinate Rademacher process embedded in the finite discrete family |
| `finDiscrete_rademacher_mgf_bound` | `Covering.FiniteDiscreteDudley` | Embedded Rademacher process increments satisfy the sub-Gaussian MGF bound |
| `finDiscreteRademacherProcess` | `Covering.FiniteDiscreteDudley` | The embedded Rademacher process packaged as a finite sub-Gaussian process over `Fin n` |
| `finDiscreteDyadicNet` | `Covering.FiniteDiscreteDudley` | Full finite net on `Fin n` at every dyadic scale |
| `finDiscreteDyadicCoverCount` | `Covering.FiniteDiscreteDudley` | Explicit adjacent-scale cover-count envelope `n * n` |
| `finDiscreteDyadicNet_dist` | `Covering.FiniteDiscreteDudley` | Finite discrete nets use the process metric |
| `finDiscreteDyadicNet_coveringNumber` | `Covering.FiniteDiscreteDudley` | The full finite discrete net has covering number `n` |
| `finDiscreteDyadicNet_coverCount_le` | `Covering.FiniteDiscreteDudley` | Adjacent finite-discrete covering-number products are bounded by the `n * n` envelope |
| `finDiscreteDyadicNetSequence` | `Covering.FiniteDiscreteDudley` | General `FiniteDyadicNetSequence` instance for `Fin n` with `[Fact (2 ≤ n)]` |
| `finDiscreteDudleyInstance` | `Covering.FiniteDiscreteDudley` | Packaged finite dyadic Dudley instance for the `Fin n` embedded Rademacher process |
| `finDiscreteRademacher_projected_dudley_m_bound` | `Covering.FiniteDiscreteDudley` | Arbitrary finite-horizon projected Dudley bound for the embedded Rademacher process routed through the packaged finite dyadic Dudley API |
| `finDiscreteRademacherSup` | `Covering.FiniteDiscreteDudley` | Supremum functional for the embedded Rademacher process over `Fin n` |
| `finDiscreteRademacherSup_true` | `Covering.FiniteDiscreteDudley` | The supplied supremum is nontrivial: it equals `1` on the positive Rademacher outcome |
| `finDiscreteRademacherSup_le_projectedSup` | `Covering.FiniteDiscreteDudley` | Terminal projected-net adapter for the finite-discrete supplied supremum |
| `finDiscreteRademacherSupAdapter` | `Covering.FiniteDiscreteDudley` | Supplied-supremum adapter for the finite-discrete packaged Dudley instance |
| `finDiscreteRademacherSup_dudley_m_bound` | `Covering.FiniteDiscreteDudley` | Supplied-supremum finite Dudley bound for the embedded Rademacher process routed through the packaged finite dyadic Dudley API |

## Unit-interval Dudley example

| Declaration | Module | Role |
|---|---|---|
| `UnitInterval` | `Covering.UnitIntervalDudley` | The closed interval `[0,1]` as a metric index type |
| `unitInterval_totallyBounded_univ` | `Covering.UnitIntervalDudley` | The unit interval is totally bounded |
| `unitIntervalFiniteNet_covers` | `Covering.UnitIntervalDudley` | Total-bounded finite net covers the unit interval at a supplied radius |
| `unitIntervalDyadicFiniteNet_covers` | `Covering.UnitIntervalDudley` | Dyadic total-bounded finite net covers the unit interval at the dyadic chaining radius |
| `unitIntervalDyadicGridCenter_leftEndpoint` | `Covering.UnitIntervalDudley` | The reusable dyadic grid center map contains the left endpoint |
| `unitIntervalDyadicGridCenter_rightEndpoint` | `Covering.UnitIntervalDudley` | The reusable dyadic grid center map contains the right endpoint |
| `unitIntervalDyadicGrid_card` | `Covering.UnitIntervalDudley` | Level-`k` dyadic grid has cardinality `2^k + 1` |
| `unitIntervalDyadicGridPairCoverCount_zero` | `Covering.UnitIntervalDudley` | The first adjacent dyadic grid pair count is `15` |
| `unitIntervalDyadicGridFloorProject` | `Covering.UnitIntervalDudley` | Floor projection from `[0,1]` to the level-`k` dyadic grid |
| `unitIntervalDyadicGridFloorProject_dist_le` | `Covering.UnitIntervalDudley` | Floor-projected dyadic grid covers `[0,1]` at spacing radius `1 / 2^k` |
| `unitIntervalDyadicGridNet_covers` | `Covering.UnitIntervalDudley` | Generic dyadic finite net covers `[0,1]` at spacing radius `1 / 2^k` |
| `unitIntervalDyadicGridNet_coveringNumber` | `Covering.UnitIntervalDudley` | Generic dyadic finite net has `2^k + 1` centers |
| `unitIntervalDyadicGridNet_coveringNumber_one` | `Covering.UnitIntervalDudley` | Level-`1` generic dyadic finite net has `3` centers |
| `unitIntervalDyadicGridNet_coveringNumber_two` | `Covering.UnitIntervalDudley` | Level-`2` generic dyadic finite net has `5` centers |
| `unitIntervalDyadicGridNet_coveringNumberPair_zero` | `Covering.UnitIntervalDudley` | Level-`1` and level-`2` generic dyadic finite-net covering-number product is the first dyadic pair count |
| `unitIntervalDyadicGridRoundProject` | `Covering.UnitIntervalDudley` | Rounded nearest-grid projection from `[0,1]` to the level-`k` dyadic grid |
| `unitIntervalDyadicGridRoundProject_zero` | `Covering.UnitIntervalDudley` | Rounded dyadic projection fixes the left endpoint |
| `unitIntervalDyadicGridRoundProject_one` | `Covering.UnitIntervalDudley` | Rounded dyadic projection fixes the right endpoint |
| `unitIntervalDyadicGridRoundProject_dist_le` | `Covering.UnitIntervalDudley` | Rounded dyadic grid covers `[0,1]` at half-spacing radius `1 / 2^(k+1)` |
| `unitIntervalDyadicRoundedGridNet_covers` | `Covering.UnitIntervalDudley` | Rounded generic dyadic finite net covers `[0,1]` at half-spacing radius `1 / 2^(k+1)` |
| `unitIntervalDyadicRoundedGridNet_coveringNumber` | `Covering.UnitIntervalDudley` | Rounded generic dyadic finite net has `2^k + 1` centers |
| `unitIntervalDyadicRoundedGridNet_coveringNumber_one` | `Covering.UnitIntervalDudley` | Level-`1` rounded dyadic finite net has `3` centers |
| `unitIntervalDyadicRoundedGridNet_coveringNumber_two` | `Covering.UnitIntervalDudley` | Level-`2` rounded dyadic finite net has `5` centers |
| `unitIntervalDyadicRoundedGridNet_coveringNumberPair_zero` | `Covering.UnitIntervalDudley` | Level-`1` and level-`2` rounded dyadic finite-net covering-number product is the first dyadic pair count |
| `unitIntervalRoundedDyadicGridIndex` | `Covering.UnitIntervalDudley` | Shifted rounded dyadic grid index sequence, starting at level `1` |
| `unitIntervalRoundedDyadicGridNet` | `Covering.UnitIntervalDudley` | Shifted rounded dyadic finite-net sequence for finite-scale Dudley chaining |
| `unitIntervalRoundedDyadicGridCoverCount` | `Covering.UnitIntervalDudley` | Adjacent-level covering-product envelope for the shifted rounded dyadic sequence |
| `monotone_unitIntervalRoundedDyadicGridCoverCount` | `Covering.UnitIntervalDudley` | Rounded dyadic adjacent-level cover counts are monotone in the scale |
| `monotone_unitIntervalRoundedDyadicGridEntropy` | `Covering.UnitIntervalDudley` | Rounded dyadic entropy-at-scale sequence is monotone |
| `unitIntervalRoundedDyadicGridEntropy_prefixSup` | `Covering.UnitIntervalDudley` | Prefix-sup envelope collapses for the rounded dyadic entropy sequence |
| `unitIntervalRoundedDyadicGridDudleyInstance` | `Covering.UnitIntervalDudley` | Packaged finite dyadic Dudley instance for the rounded unit-interval grid sequence |
| `unitIntervalRoundedDyadicGridNet_dist` | `Covering.UnitIntervalDudley` | Shifted rounded dyadic finite nets use the Rademacher process metric |
| `unitIntervalRoundedDyadicGridNet_radius_pos` | `Covering.UnitIntervalDudley` | Adjacent rounded dyadic radii have positive sum at every scale |
| `unitIntervalRoundedDyadicGridNet_radius_geometric` | `Covering.UnitIntervalDudley` | Adjacent rounded dyadic radii satisfy the geometric chaining radius budget |
| `unitIntervalRoundedDyadicGridNet_pair_card_gt_one` | `Covering.UnitIntervalDudley` | Adjacent rounded dyadic projection-pair family is nontrivial at every scale |
| `unitIntervalRoundedDyadicGridNet_coveringNumber_product` | `Covering.UnitIntervalDudley` | Adjacent rounded dyadic covering-number product equals the reusable cover-count envelope |
| `unitIntervalRoundedDyadicGridNet_coverCount_le` | `Covering.UnitIntervalDudley` | Adjacent rounded dyadic covering-number product is bounded by the cover-count envelope |
| `unitIntervalRoundedDyadicGridNet_radius_pos_range` | `Covering.UnitIntervalDudley` | Range wrapper for positive adjacent rounded dyadic radii over any finite horizon |
| `unitIntervalRoundedDyadicGridNet_radius_geometric_range` | `Covering.UnitIntervalDudley` | Range wrapper for the geometric radius budget over any finite horizon |
| `unitIntervalRoundedDyadicGridNet_pair_card_gt_one_range` | `Covering.UnitIntervalDudley` | Range wrapper for nontrivial adjacent projection-pair families over any finite horizon |
| `unitIntervalRoundedDyadicGridNet_coverCount_le_range` | `Covering.UnitIntervalDudley` | Range wrapper for the adjacent rounded-grid covering-product envelope over any finite horizon |
| `unitIntervalHalfMeshNet_covers` | `Covering.UnitIntervalDudley` | Explicit three-point mesh covers `[0,1]` at radius `1/4` |
| `unitIntervalHalfMeshNet_coveringNumber` | `Covering.UnitIntervalDudley` | Explicit half mesh has covering number `3` |
| `unitIntervalQuarterMeshNet_covers` | `Covering.UnitIntervalDudley` | Explicit five-point mesh covers `[0,1]` at radius `1/8` |
| `unitIntervalQuarterMeshNet_coveringNumber` | `Covering.UnitIntervalDudley` | Explicit quarter mesh has covering number `5` |
| `unitIntervalHalfQuarterPair_card_gt_one` | `Covering.UnitIntervalDudley` | Adjacent half/quarter projection-pair family is nontrivial |
| `unitIntervalHalfQuarter_coveringNumber_product` | `Covering.UnitIntervalDudley` | Half/quarter covering-number product is `15` |
| `unitIntervalHalfQuarter_coveringNumber_product_eq_dyadicGridPairCoverCount_zero` | `Covering.UnitIntervalDudley` | The half/quarter product is identified with the first adjacent dyadic grid pair count |
| `unitInterval_rademacherLinear_mgf_bound` | `Covering.UnitIntervalDudley` | Rademacher linear process increment satisfies the sub-Gaussian MGF bound |
| `unitIntervalRademacherLinearProcess_increment_mgf` | `Covering.UnitIntervalDudley` | The packaged finite sub-Gaussian process has the required increment MGF |
| `unitIntervalRademacherLinearSup_expectation` | `Covering.UnitIntervalDudley` | The supplied supremum has expectation `1/2` |
| `unitIntervalRademacherLinearSup_upper` | `Covering.UnitIntervalDudley` | The supplied supremum upper-bounds the full non-finite unit-interval family |
| `unitIntervalRademacherLinearSup_attained` | `Covering.UnitIntervalDudley` | The supplied supremum is attained at an endpoint |
| `unitIntervalRademacherLinearSup_isLeastUpperBound` | `Covering.UnitIntervalDudley` | The supplied supremum is the least upper bound over the non-finite unit-interval family |
| `unitIntervalRademacherLinearSup_isLUB_range` | `Covering.UnitIntervalDudley` | The supplied supremum is the least upper bound of the actual process range |
| `unitIntervalRademacherLinearSup_sSup_range` | `Covering.UnitIntervalDudley` | The supplied supremum equals the order supremum of the actual process range |
| `unitIntervalRademacherLinear_halfQuarter_increment_log15_bound` | `Covering.UnitIntervalDudley` | Half/quarter projection-pair increment pays the concrete `log 15` entropy term |
| `unitIntervalRademacherLinear_projectedQuarterMesh_dudley_log15_bound` | `Covering.UnitIntervalDudley` | Projected quarter-mesh supremum satisfies the finite-net Dudley bound with a `sqrt(log 15)` prefix envelope |
| `unitIntervalRademacherLinearSup_projectedQuarterMesh_dudley_log15_bound` | `Covering.UnitIntervalDudley` | The nonzero supplied supremum routes through the projected quarter-mesh Dudley bound |
| `unitIntervalRademacherLinearSup_projectedQuarterMesh_dudley_log15_bound_eval` | `Covering.UnitIntervalDudley` | The projected quarter-mesh supplied-supremum bound evaluated to `1 + sqrt 2 * sqrt(log 15)` |
| `unitIntervalRademacherLinear_roundedDyadicGrid_dudley_log15_bound` | `Covering.UnitIntervalDudley` | Rounded generic dyadic-grid projected supremum satisfies the finite-net Dudley bound with a `sqrt(log 15)` prefix envelope |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_log15_bound` | `Covering.UnitIntervalDudley` | The nonzero supplied supremum routes through the rounded generic dyadic-grid Dudley bound |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_log15_bound_eval` | `Covering.UnitIntervalDudley` | The rounded-grid supplied-supremum bound evaluated to `1 + sqrt 2 * sqrt(log 15)` |
| `unitIntervalRademacherLinear_roundedDyadicGrid_dudley_m2_bound` | `Covering.UnitIntervalDudley` | Three-level rounded dyadic-grid projected supremum satisfies the finite-net Dudley bound with reusable adjacent cover counts |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_m2_bound` | `Covering.UnitIntervalDudley` | The nonzero supplied supremum routes through the `m = 2` rounded dyadic-grid Dudley bound |
| `unitIntervalRademacherLinear_roundedDyadicGrid_dudley_m_bound` | `Covering.UnitIntervalDudley` | Arbitrary finite-horizon rounded dyadic-grid projected supremum Dudley bound routed through the packaged API |
| `unitIntervalRademacherLinear_roundedDyadicGrid_dudley_m_bound_prefixFree` | `Covering.UnitIntervalDudley` | Arbitrary finite-horizon projected rounded-grid Dudley bound with the prefix-sup envelope removed |
| `unitIntervalRademacherLinearSup_le_projectedRoundedDyadicGridSup` | `Covering.UnitIntervalDudley` | Endpoint adapter from the supplied supremum to any rounded dyadic projected finite supremum |
| `unitIntervalRademacherLinear_projectedRoundedDyadicGridSup_eq` | `Covering.UnitIntervalDudley` | Projected finite supremum over any rounded dyadic grid equals the supplied supremum |
| `unitIntervalRademacherLinearSupRoundedDyadicGridAdapter` | `Covering.UnitIntervalDudley` | Supplied-supremum adapter for the packaged rounded unit-interval Dudley instance |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_m_bound` | `Covering.UnitIntervalDudley` | Arbitrary finite-horizon rounded dyadic-grid Dudley bound for the supplied supremum routed through the packaged API |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_m_bound_prefixFree` | `Covering.UnitIntervalDudley` | Arbitrary finite-horizon supplied-supremum rounded-grid Dudley bound with the prefix-sup envelope removed |
| `unitIntervalRademacherLinear_roundedDyadicGrid_dudley_m3_bound` | `Covering.UnitIntervalDudley` | Named `m = 3` projected rounded dyadic-grid Dudley corollary |
| `unitIntervalRademacherLinearSup_roundedDyadicGrid_dudley_m3_bound` | `Covering.UnitIntervalDudley` | Named `m = 3` supplied-supremum rounded dyadic-grid Dudley corollary |
| `unitIntervalRademacherLinearSup_dudley_m0_bound` | `Covering.UnitIntervalDudley` | Coarse finite-horizon `m = 0` Dudley bound for the supplied supremum |
| `unitIntervalRademacherLinearSup_dudley_m1_bound_of_entropy` | `Covering.UnitIntervalDudley` | First-scale supplied-supremum Dudley bound under an explicit entropy envelope |
| `unitIntervalRademacherLinearSup_dudley_m1_bound_constEntropy_eval` | `Covering.UnitIntervalDudley` | Constant-envelope first-scale bound evaluated to a scalar expression |
| `unitIntervalChainingPairCountEnvelope` | `Covering.ContinuousDudleyUnitIntervalCovering` | Real-radius half-open pair-count chaining envelope for `[0,1]`; not a metric covering number |
| `unitIntervalPairCountEntropy_eq_pair_count_sample` | `Covering.ContinuousDudleyUnitIntervalCovering` | The staircase entropy samples the rounded-grid adjacent pair-count product at every dyadic radius |
| `unitInterval_pairCountEntropy_nonconstant` | `Covering.ContinuousDudleyUnitIntervalCovering` | The pair-count entropy integrand is nonconstant |
| `unitInterval_pairCountEntropy_integral_positive` | `Covering.ContinuousDudleyUnitIntervalCovering` | The pair-count entropy integrand has positive interval mass |
| `continuous_dudley_oneStep_entropy_integral_iSup_unitInterval_pairCountEnvelope` | `Covering.ContinuousDudleyUnitIntervalCovering` | Guarded continuous Dudley capstone for `[0,1]` with the pair-count chaining envelope integrand |

## Stability and PAC-Bayes foundations

| Declaration | Module | Bound |
|---|---|---|
| `trainingLoss_hasBoundedDifferences` | `AlgorithmicStability` | Uniform stability gives bounded differences for training loss |
| `stability_genGap_hasBoundedDifferences` | `AlgorithmicStability` | Uniform stability gives bounded differences for the gen gap scaffold |
| `FiniteCoordinateSwapIdentity` | `AlgorithmicStability` | Finite coordinate-swap symmetry predicate for explicit sample weights |
| `finiteProductSampleWeight` | `AlgorithmicStability` | Iid finite product sample weights `∏ k, p (S k)` |
| `finiteProductSampleWeight_coordinateSwapIdentity` | `AlgorithmicStability` | Finite iid product weights satisfy the coordinate-swap identity |
| `expectedFiniteStabilityGap_le_uniformStability_of_coordinateSwap` | `AlgorithmicStability` | Uniform stability gives finite expected gap `≤ β` under a finite swap identity |
| `expectedFiniteStabilityGap_le_uniformStability_finiteProduct` | `AlgorithmicStability` | Uniform stability gives finite iid product-weight expected gap `≤ β` |
| `abs_expectedFiniteStabilityGap_le_uniformStability_of_coordinateSwap` | `AlgorithmicStability` | Uniform stability gives finite two-sided expected stability gap `≤ β` under a finite swap identity |
| `abs_expectedFiniteStabilityGap_le_uniformStability_finiteProduct` | `AlgorithmicStability` | Uniform stability gives finite iid two-sided expected stability gap `≤ β` |
| `expectedFiniteGeneralizationGap_le_uniformStability_of_coordinateSwap` | `AlgorithmicStability` | Literal finite `E[R(A(S)) - Rhat_S(A(S))] ≤ β` wrapper under a finite swap identity |
| `expectedFiniteGeneralizationGap_le_uniformStability_finiteProduct` | `AlgorithmicStability` | Literal finite iid product-weight `E[R(A(S)) - Rhat_S(A(S))] ≤ β` wrapper |
| `abs_expectedFiniteGeneralizationGap_le_uniformStability_of_coordinateSwap` | `AlgorithmicStability` | Literal finite absolute expected generalization-gap wrapper under a finite swap identity |
| `abs_expectedFiniteGeneralizationGap_le_uniformStability_finiteProduct` | `AlgorithmicStability` | Literal finite iid product-weight absolute expected generalization-gap wrapper |
| `finiteClass_loss_measurable` | `AlgorithmicStability` | Finite per-hypothesis loss measurability gives joint loss measurability |
| `boundedLoss_selectedLoss_integrable` | `AlgorithmicStability` | Bounded finite-class selected loss is integrable under `μⁿ × μ` |
| `boundedLoss_updateSelectedLoss_integrable` | `AlgorithmicStability` | Bounded coordinate-updated selected loss is integrable under `μⁿ × μ` |
| `boundedLoss_coordinateSelectedLoss_integrable` | `AlgorithmicStability` | Bounded empirical coordinate loss is integrable under `μⁿ` |
| `expectedStabilityGap_le_uniformStability_piMeasure_of_boundedLoss` | `AlgorithmicStability` | Product-measure expected gap `≤ β` with bounded-loss integrability discharged |
| `abs_expectedStabilityGap_le_uniformStability_piMeasure_of_boundedLoss` | `AlgorithmicStability` | Product-measure two-sided expected gap `≤ β` with bounded-loss integrability discharged |
| `mcdiarmid_inequality_iid_const_width` | `Stability.BousquetElisseeff` | Iid bounded-differences upper tail with the sharp McDiarmid constant |
| `bousquet_elisseeff_expectedGap_variant` | `Stability.BousquetElisseeff` | Stability high-probability bound with explicit expected-gap and measurability hypotheses |
| `bousquet_elisseeff_expectedGap_variant_of_boundedLoss` | `Stability.BousquetElisseeff` | Bounded-loss finite-class wrapper for the sharp stability high-probability theorem |
| `bousquet_elisseeff_uniform_stability_corollary` | `Stability.BousquetElisseeff` | `β = c0 / n` stability corollary for the sharp variant |
| `bousquet_elisseeff_uniform_stability_corollary_of_boundedLoss` | `Stability.BousquetElisseeff` | Bounded-loss finite-class `β = c0 / n` high-probability stability corollary |
| `exp_le_quadratic_of_le` | `Probability.BernsteinMGF` | Pointwise Bennett inequality for a centered bounded variable |
| `bennett_mgf_le_one_add` | `Probability.BernsteinMGF` | Finite Bennett MGF with the affine variance factor retained |
| `bennett_mgf` | `Probability.BernsteinMGF` | Finite centered bounded-variance Bennett MGF |
| `bennett_mgf_subgamma` | `Probability.BernsteinMGF` | Sub-Gamma denominator form of the finite Bennett MGF |
| `bernstein_tail` | `Probability.BernsteinMGF` | One-sample finite Bernstein upper-tail bound |
| `averaged_bernstein_tail` | `Probability.BernsteinMGF` | Iid product-weight Bernstein tail with the `n * eps^2` exponent |
| `BernsteinCondition` | `Rademacher.Localized` | Finite Bernstein condition: excess-loss second moment controlled by excess risk |
| `localizedEmpiricalRademacherComplexity_nonneg_of_zero` | `Rademacher.Localized` | Localized empirical Rademacher complexity is nonnegative when the class contains an identically zero excess-loss comparator |
| `localizedEmpiricalRademacherComplexity_mono` | `Rademacher.Localized` | Finite localized empirical Rademacher complexity is monotone under predicate inclusion |
| `localizedExcessRiskEmpiricalRademacherComplexity_nonneg` | `Rademacher.Localized` | Excess-risk localized empirical Rademacher complexity is nonnegative because the comparator belongs to every nonnegative radius |
| `localizedExcessRiskEmpiricalRademacherComplexity_le_secondMoment` | `Rademacher.Localized` | Bernstein embeds excess-risk localized complexity into second-moment localized complexity |
| `FixedPointUpperCertificate` | `Rademacher.Localized` | Deterministic envelope certificate: above `rStar`, the localized envelope is below the identity |
| `localizedSecondMomentEmpiricalRademacherComplexity_le_of_fixedPointCertificate` | `Rademacher.Localized` | Envelope bound plus fixed-point certificate controls second-moment localized empirical complexity by its radius |
| `localizedExcessRiskEmpiricalRademacherComplexity_le_of_bernstein_fixedPointCertificate` | `Rademacher.Localized` | Bernstein bridge plus fixed-point certificate controls excess-risk localized empirical complexity by `c * r` |
| `LocalizedDeviationCertificate` | `Rademacher.Localized` | Deterministic localized concentration-event interface for population excess risk versus empirical excess risk |
| `localizedUpperDeviation` | `Rademacher.Localized` | Finite localized supremum of population-minus-empirical excess-risk gaps |
| `localizedUpperDeviationEvent` | `Rademacher.Localized` | Sample event where the localized upper-deviation statistic is bounded |
| `localizedSampleDependentUpperDeviationEvent` | `Rademacher.Localized` | Sample-dependent localized upper-deviation event for random-threshold arguments |
| `localizedFastRateUpperDeviationEvent` | `Rademacher.Localized` | Named random-threshold event used by the finite fast-rate shell |
| `localizedPointwiseUpperDeviationBadEventMass` | `Rademacher.Localized` | Finite weighted mass of one pointwise upper-deviation bad event |
| `localizedPointwiseSampleDependentUpperDeviationBadEventMass` | `Rademacher.Localized` | Finite weighted mass of one pointwise upper-deviation bad event with a sample-dependent threshold |
| `localizedUpperDeviationBadEventMass` | `Rademacher.Localized` | Finite weighted mass outside the localized upper-deviation event |
| `localizedSampleDependentUpperDeviationBadEventMass` | `Rademacher.Localized` | Finite weighted mass outside a sample-dependent localized upper-deviation event |
| `localizedFastRateUpperDeviationBadEventMass` | `Rademacher.Localized` | Finite weighted mass outside the named fast-rate random-threshold localized event |
| `localizedPointwiseUpperDeviationExpMoment` | `Rademacher.Localized` | Finite weighted exponential moment for one localized upper-deviation gap |
| `localizedPointwiseSampleDependentUpperDeviationShiftedExpMoment` | `Rademacher.Localized` | Shifted exponential moment for one localized upper-deviation gap with a sample-dependent threshold |
| `localizedPointwiseUpperDeviationBadEventMass_le_expMoment_div` | `Rademacher.Localized` | Pointwise Markov adapter from an exponential-moment budget to an upper-deviation bad-event mass |
| `localizedPointwiseSampleDependentUpperDeviationBadEventMass_le_shiftedExpMoment` | `Rademacher.Localized` | Pointwise sample-dependent bad-event mass controlled by its shifted exponential moment |
| `localizedPointwiseSampleDependentUpperDeviationShiftedExpMoment_le_fixedExpMoment_div` | `Rademacher.Localized` | Sample-dependent shifted moment controlled by a fixed-threshold exponential moment under a pointwise lower bound on the random threshold |
| `localizedPointwiseSampleDependentUpperDeviationShiftedExpMoment_add_const` | `Rademacher.Localized` | Fixed slack added to a sample-dependent threshold factors out of the shifted exponential moment |
| `localizedPointwiseUpperDeviationExpMoment_finiteProduct_le_of_single` | `Rademacher.Localized` | Finite iid product MGF bridge for one localized upper-deviation gap from a one-coordinate MGF budget |
| `localizedOneCoordinateDeviationMGF_le_of_excessLoss_mem_Icc_neg_one_one` | `Rademacher.Localized` | Bounded excess losses in `[-1,1]` supply the localized one-coordinate MGF budget |
| `localizedUpperDeviationBadEventMass_le_sum_pointwise` | `Rademacher.Localized` | Finite weighted union bound: localized upper-deviation bad-event mass is controlled by pointwise localized bad-event masses |
| `localizedSampleDependentUpperDeviationBadEventMass_le_sum_pointwise` | `Rademacher.Localized` | Sample-dependent localized upper-deviation bad-event mass is controlled by pointwise sample-dependent bad-event masses |
| `localizedUpperDeviationBadEventMass_le_sum_tails` | `Rademacher.Localized` | Localized bad-event mass controlled by supplied pointwise tail budgets |
| `localizedSampleDependentUpperDeviationBadEventMass_le_sum_tails` | `Rademacher.Localized` | Sample-dependent localized bad-event mass controlled by supplied pointwise tail budgets |
| `localizedUpperDeviationBadEventMass_le_sum_expMoment_div` | `Rademacher.Localized` | Localized bad-event mass controlled by summed pointwise exponential-moment budgets |
| `localizedSampleDependentUpperDeviationBadEventMass_le_sum_shiftedExpMoment` | `Rademacher.Localized` | Sample-dependent localized bad-event mass controlled by summed shifted exponential-moment budgets |
| `localizedFastRateUpperDeviationBadEventMass_le_sum_shiftedExpMoment` | `Rademacher.Localized` | Named fast-rate bad-event mass controlled by shifted exponential-moment budgets |
| `localizedFastRatePointwiseShiftedExpMoment_le_centered_div` | `Rademacher.Localized` | Algebraic interface: factors the fixed slack out of the shifted moment. Conservative-only (per-hypothesis centered moment ≤ fixed moment); names the whole-supremum obligation, does not discharge it |
| `localizedFastRateUpperDeviationBadEventMass_le_sum_centeredShiftedExpMoment_div` | `Rademacher.Localized` | Algebraic interface: bad-event mass via summed centered moments and a fixed-slack denominator. Conservative-only union bound; not a non-conservative concentration result |
| `localizedFastRatePointwiseShiftedExpMoment_finiteProduct_le_boundedExcess` | `Rademacher.Localized` | Bounded-excess finite-product shifted-moment budget for one hypothesis in the named fast-rate random-threshold event |
| `localizedUpperDeviationBadEventMass_finiteProduct_le_sum_boundedExcess` | `Rademacher.Localized` | Iid product-weight localized bad-event mass bound under pointwise `[-1,1]` excess-loss assumptions |
| `localizedUpperDeviationBadEventMass_finiteProduct_le_delta_boundedExcess` | `Rademacher.Localized` | Delta-form iid product-weight localized concentration bound under pointwise `[-1,1]` excess-loss assumptions |
| `localizedUpperDeviationBadEventMass_le_delta` | `Rademacher.Localized` | Delta-form finite localized concentration adapter from supplied pointwise tail budgets |
| `localizedSampleDependentUpperDeviationBadEventMass_le_fixed` | `Rademacher.Localized` | Sample-dependent bad-event mass is controlled by a fixed-threshold bad-event mass when the random threshold is pointwise larger |
| `localizedFastRateUpperDeviationBadEventMass_le_fixed_epsilon` | `Rademacher.Localized` | Named fast-rate bad-event mass is controlled by the fixed-`ε` bad-event mass using nonnegativity of the empirical localized complexity |
| `localizedFastRateUpperDeviationBadEventMass_finiteProduct_le_delta_boundedExcess` | `Rademacher.Localized` | Conservative finite product-mass bound for the named fast-rate event by reduction to the fixed-threshold bounded-excess theorem |
| `localizedDeviationCertificate_of_mem_upperDeviationEvent` | `Rademacher.Localized` | Event membership constructs the deterministic localized deviation certificate |
| `finiteExcessRisk_le_of_localizedDeviation_empirical_nonpos` | `Rademacher.Localized` | Localized deviation plus nonpositive empirical excess risk controls population excess risk by the deviation slack |
| `finiteExcessRisk_le_of_localizedUpperDeviationEvent_empirical_nonpos` | `Rademacher.Localized` | Fixed-threshold localized upper-deviation event payoff for empirical competitors |
| `localizedFiniteClassHighConfidence_empirical_nonpos_boundedExcess` | `Rademacher.Localized` | Fixed-threshold finite high-confidence localized statement combining bounded-excess bad-event mass with the empirical-competitor payoff |
| `centeredSecondMoment_le_of_bernstein_localized` | `Rademacher.Localized` | Variance proxy for the centered excess-loss deviation is bounded by `c * r` on the localized class |
| `localizedFiniteClassBernsteinHighConfidence_empirical_nonpos` | `Rademacher.Localized` | Finite localized Bernstein high-confidence theorem with bad-event mass bounded by the averaged Bernstein tail and fixed-threshold payoff |
| `finiteExcessRisk_le_of_localizedSampleDependentUpperDeviationEvent_empirical_nonpos` | `Rademacher.Localized` | Sample-dependent localized upper-deviation event payoff for empirical competitors |
| `localizedSampleDependentHighConfidence_empirical_nonpos` | `Rademacher.Localized` | Supplied-mass high-confidence adapter for sample-dependent localized upper-deviation events |
| `localizedSampleDependentHighConfidence_empirical_nonpos_of_shiftedExpMoment` | `Rademacher.Localized` | Sample-dependent high-confidence adapter from shifted exponential-moment budgets |
| `finiteExcessRisk_le_of_localizedDeviation_bernstein_fixedPoint` | `Rademacher.Localized` | Localized deviation plus Bernstein/fixed-point control gives a finite fast-rate shell |
| `finiteExcessRisk_le_of_localizedUpperDeviationEvent_bernstein_fixedPoint` | `Rademacher.Localized` | Event-facing finite fast-rate shell, reducing the remaining localized task to proving the upper-deviation event |
| `finiteExcessRisk_le_of_localizedFastRateUpperDeviationEvent_bernstein_fixedPoint` | `Rademacher.Localized` | Fast-rate shell stated through the named sample-dependent upper-deviation event |
| `localizedFastRateHighConfidence_bernstein_fixedPoint_of_shiftedExpMoment` | `Rademacher.Localized` | Assumption-facing high-confidence finite fast-rate wrapper from shifted exponential-moment budgets |
| `localizedFastRateHighConfidence_bernstein_fixedPoint_of_centeredShiftedExpMoment` | `Rademacher.Localized` | Assumption-facing high-confidence wrapper from supplied centered shifted-moment budgets. Interface only — the budgets it consumes are conservative-only per hypothesis |
| `localizedFastRateHighConfidence_bernstein_fixedPoint_boundedExcess` | `Rademacher.Localized` | Conservative finite fast-rate high-confidence wrapper pairing the bounded-excess bad-event mass with the Bernstein/fixed-point payoff |
| `IsPMF.toPMF` | `PACBayes.FinitePMFBridge` | Convert a FormalSLT finite nonnegative real PMF into Mathlib's `PMF` type |
| `IsPMF.integral_toPMF_eq_sum` | `PACBayes.FinitePMFBridge` | Integration against the Mathlib `PMF` induced by a FormalSLT finite PMF equals the corresponding finite weighted sum |
| `integral_toPMF_eq_posteriorAverage` | `PACBayes.FinitePMFBridge` | FormalSLT's finite posterior average is the Bochner integral against the associated Mathlib probability measure |
| `toPMF_toMeasure_absolutelyContinuous_of_support` | `PACBayes.FinitePMFBridge` | Posterior-support inclusion in the prior induces absolute continuity between the associated Mathlib probability measures |
| `informationTheory_klDiv_toPMF_eq_of_support` | `PACBayes.FinitePMFBridge` | Under posterior-support inclusion in the prior, Mathlib's extended-real KL divergence equals `ENNReal.ofReal` of FormalSLT's finite KL sum |
| `toReal_informationTheory_klDiv_toPMF_eq_of_support` | `PACBayes.FinitePMFBridge` | Real-valued form of the support-aware finite/Mathlib KL identity |
| `klDiv_nonneg_of_support` | `PACBayes.FinitePMFBridge` | FormalSLT's finite KL sum is nonnegative under posterior-support inclusion in the prior |
| `klDiv_nonneg` | `PACBayesKL` | Finite KL divergence is nonnegative under full support |
| `donsker_varadhan` | `PACBayesKL` | `sum ρ_i f_i <= KL(ρ||π) + log(sum π_i exp(f_i))` |
| `continuous_donsker_varadhan` | `PACBayes.ContinuousChangeOfMeasure` | Measure-theoretic Donsker-Varadhan bound from Radon-Nikodym tilting |
| `continuous_catoni_changeOfMeasure_bound` | `PACBayes.ContinuousChangeOfMeasure` | Continuous fixed-`lambda` Catoni change-of-measure bound from a prior log-MGF certificate |
| `continuousPriorPosterior_certificate_derived` | `PACBayes.ContinuousPriorPosterior` | Continuous prior/posterior certificate with the PAC gate derived by change of measure |
| `pacbayes_changeOfMeasure` | `PACBayesMcAllester` | Rescaled finite Donsker-Varadhan change-of-measure inequality |
| `pacbayes_mcallester_deterministic` | `PACBayesMcAllester` | Deterministic PAC-Bayes posterior bound from a prior log-MGF certificate |
| `pacbayes_mcallester_subGaussian` | `PACBayesMcAllester` | Fixed-`λ` sub-Gaussian deterministic PAC-Bayes bound |
| `pacbayes_mcallester_sqrt` | `PACBayesMcAllester` | Deterministic sqrt-form bound under a uniform-in-`λ` MGF certificate |
| `finiteEmpiricalRisk` | `PACBayesFiniteProductMGF` | Finite empirical risk for a real-valued loss |
| `finiteProduct_mgf_empiricalRiskDeviation_eq_pow` | `PACBayesFiniteProductMGF` | Exact iid product factorization of `E exp(lam * (R_i - Rhat_i))` |
| `finiteProduct_mgf_empiricalRiskDeviation_le_of_single` | `PACBayesFiniteProductMGF` | Single-coordinate MGF budget lifts to the finite sample-average MGF |
| `finitePriorAveraged_mgf_empiricalRiskDeviation_le` | `PACBayesFiniteProductMGF` | Prior-averaged finite iid empirical-risk-deviation MGF bound |
| `oneCoordinate_boundedLoss_mgf` | `PACBayesBoundedLoss` | `[0,1]` bounded-loss one-coordinate MGF instantiation |
| `sampleAverage_boundedLoss_mgf` | `PACBayesBoundedLoss` | Finite sample-average bounded-loss MGF bound |
| `priorAveraged_boundedLoss_mgf` | `PACBayesBoundedLoss` | Prior-averaged bounded-loss MGF bound |
| `priorAveraged_boundedLoss_mgf_badEventMass_le_delta` | `PACBayesBoundedLoss` | Finite Markov bad-event bound for the prior MGF |
| `posteriorRisk_bound_of_priorDeviationMGF_le` | `PACBayesBoundedLoss` | Deterministic posterior-risk adapter from a prior MGF certificate |
| `finiteCatoni_badEventMass_le_delta` | `PACBayesBoundedLoss` | Finite `[0,1]` Catoni-style PAC-Bayes posterior-risk bad-event bound |
| `catoni_fixedLambda_budget_eq_sqrt` | `PACBayesBoundedLoss` | Fixed-λ Catoni penalty optimized to a square-root budget |
| `posteriorRisk_bound_of_priorDeviationMGF_le_complexity_sqrt` | `PACBayesBoundedLoss` | Deterministic fixed-budget McAllester-style posterior-risk adapter |
| `finiteMcAllesterBoundedComplexity_badEventMass_le_delta` | `PACBayesBoundedLoss` | Finite `[0,1]` fixed-budget McAllester-style bad-event bound |
| `finiteMcAllesterGridPeeling_badEventMass_le_delta` | `PACBayesBoundedLoss` | Finite-grid McAllester peeling bound with allocated confidence mass |
| `finiteMcAllesterGridOptimized_badEventMass_le_delta` | `PACBayesBoundedLoss` | Posterior-dependent finite-grid McAllester wrapper under an explicit bucket certificate |
| `pac_bayes_generalization` | `PACBayesBoundedLoss` | Closed PAC-Bayes good-event theorem: with product-sample mass at least `1 - delta`, every posterior satisfies the Catoni-form risk bound |
| `indicatorPopulationRisk_mem_Icc` | `PACBayes.IndicatorVariance` | Population risk of an arbitrary Boolean indicator under a finite PMF lies in `[0,1]` |
| `indicatorDeviation_centered` | `PACBayes.IndicatorVariance` | The population-centered indicator loss has exactly zero finite-PMF mean |
| `indicatorDeviation_secondMoment_eq` | `PACBayes.IndicatorVariance` | Exact finite-PMF variance identity `R * (1 - R)` for arbitrary Boolean indicator predicates |
| `finiteProductSampleWeight_isPMF` | `PACBayes.FiniteProductBernstein` | Finite i.i.d. product weights package as a PMF on the sample space |
| `indicator_oneCoordinateDeviationMGF_le` | `PACBayes.FiniteProductBernstein` | One-coordinate indicator sub-Gamma MGF using exact hypothesis-specific variance |
| `indicator_product_mgf_le` | `PACBayes.FiniteProductBernstein` | Tensorized finite-product MGF with exact `R * (1 - R)` Bernstein budget |
| `indicator_product_normalizedMGF_le_one` | `PACBayes.FiniteProductBernstein` | Hypothesis-specific normalized product MGF at fixed `0 < lambda < 3n` |
| `indicatorBernstein_normalization_eq_budget` | `PACBayes.IndicatorBernsteinMoment` | Exact identification of the product-MGF budget with scale `1/(3n)` and variance proxy `R * (1 - R) / n` |
| `indicator_expectedPriorBernsteinExpMoment_le_one` | `PACBayes.IndicatorBernsteinMoment` | Prior-averaged normalized indicator Bernstein moment under the finite i.i.d. product law |
| `indicatorFinitePACBayesBernsteinBadSamples` | `PACBayes.IndicatorBernsteinConfidence` | Samples on which some finite posterior violates the explicit fixed-tilt indicator Bernstein inequality |
| `indicator_posteriorGeneralizationGap_le_of_not_mem` | `PACBayes.IndicatorBernsteinConfidence` | Every finite posterior satisfies the explicit indicator Bernstein inequality outside the specialized bad set |
| `indicator_finitePACBayesBernstein_fixedLambda_badEventMass_le_delta` | `PACBayes.IndicatorBernsteinConfidence` | End-to-end finite i.i.d. indicator PAC-Bayes Bernstein bad-event mass bound, simultaneous over all finite posteriors |
| `indicatorBernsteinVarianceProxy_le_risk_div` | `PACBayes.IndicatorBernsteinLowRisk` | Pointwise Bernoulli self-bound `R_i(1 - R_i)/n <= R_i/n` for positive sample size |
| `posteriorIndicatorBernsteinVarianceProxy_le_risk_div` | `PACBayes.IndicatorBernsteinLowRisk` | Posterior-average self-bound `V_rho <= R_rho/n` |
| `indicator_posteriorRisk_le_lowRisk_of_not_mem` | `PACBayes.IndicatorBernsteinLowRisk` | General fixed-tilt observable risk inequality for `0 < lambda < 6n/5`, with exact rearranged coefficients |
| `indicator_posteriorRisk_le_twoThirds_of_not_mem` | `PACBayes.IndicatorBernsteinLowRisk` | At `lambda = 2n/3`, every posterior outside the parent bad set satisfies `R_rho <= (7/4) Rhat_rho + (21/(8n))(KL + log(1/delta))` |
| `indicator_posteriorRisk_le_min_one_twoThirds_of_not_mem` | `PACBayes.IndicatorBernsteinLowRisk` | Public certificate form truncating the observable low-risk bound by the universal upper bound one |
| `indicator_finitePACBayesBernstein_twoThirds_badEventMass_le_delta` | `PACBayes.IndicatorBernsteinLowRisk` | Product-law mass bound for the shared fixed-tilt exceptional set at `lambda = 2n/3` |
| `indicatorFinitePACBayesBernsteinWeightedCatalogBadSamples` | `PACBayes.IndicatorBernsteinTiltCatalog` | Single exceptional set formed by the finite union of fixed indicator-Bernstein tilt events with budgets `delta * weight j` |
| `indicator_mem_weightedCatalog_iff` | `PACBayes.IndicatorBernsteinTiltCatalog` | Membership in the weighted catalog event is equivalent to membership in at least one entrywise bad set |
| `indicator_not_mem_weightedCatalog_iff` | `PACBayes.IndicatorBernsteinTiltCatalog` | A sample is outside the catalog event exactly when it is outside every entrywise bad set |
| `indicatorFixedTiltBadSamples_subset_weightedCatalog` | `PACBayes.IndicatorBernsteinTiltCatalog` | Every entrywise indicator-Bernstein exceptional set is contained in the catalog union |
| `indicator_posteriorGeneralizationGap_le_weightedCatalog_of_not_mem` | `PACBayes.IndicatorBernsteinTiltCatalog` | On one good event, every posterior satisfies every fixed tilt in the weighted finite catalog |
| `indicator_finitePACBayesBernstein_weightedCatalog_badEventMass_le_delta` | `PACBayes.IndicatorBernsteinTiltCatalog` | Finite weighted union bound giving catalog exceptional mass at most `delta` when positive weights sum to at most one |
| `indicator_posteriorRisk_le_weightedLowRiskCatalog_of_not_mem` | `PACBayes.IndicatorBernsteinTiltCatalog` | Observable low-risk bound for every entry of the weighted finite catalog |
| `indicator_posteriorRisk_le_weightedLowRiskCatalog_selected_of_not_mem` | `PACBayes.IndicatorBernsteinTiltCatalog` | Valid post-sample and posterior-dependent selection from the fixed finite weighted tilt catalog |
| `posteriorMarginVarianceProxy` | `PACBayesBernstein` | Posterior average of a supplied per-hypothesis margin-variance proxy |
| `priorBernsteinExpMoment` | `PACBayesBernstein` | Normalized Bernstein prior exponential moment with variance and scale terms |
| `posteriorGeneralizationGap_le_bernstein_of_priorBernsteinExpMoment_le` | `PACBayesBernstein` | Deterministic fixed-sample PAC-Bayes Bernstein adapter from a prior-moment certificate |
| `finitePACBayesBernstein_fixedLambda_badEventMass_le_delta` | `PACBayesBernstein` | Finite fixed-`lambda` PAC-Bayes Bernstein bad-event bound |
| `finitePACBayesBernsteinPenalty_badEventMass_le_delta` | `PACBayesBernstein` | Posterior-dependent finite Bernstein bad-event wrapper under complexity and penalty certificates |
| `finitePACBayesBernsteinMargin_badEventMass_le_delta` | `PACBayesBernstein` | Finite supplied margin-proxy wrapper with `sqrt(2 * Vρ * Cρ) + scale * Cρ` penalty form |

## Finite empirical variance and fixed-parameter empirical-Bernstein risk

| Declaration | Module | Role |
|---|---|---|
| `finitePopulationVariance` | `PACBayes.FiniteEmpiricalVariance` | Per-hypothesis population loss variance under a finite weight function |
| `finiteEmpiricalVariance` | `PACBayes.FiniteEmpiricalVariance` | Per-hypothesis Bessel-corrected empirical loss variance |
| `orderedOffDiagonalSquaredDifference` | `PACBayes.FiniteEmpiricalVariance` | Ordered sum of squared differences across distinct sample indices |
| `finitePairwiseEmpiricalVariance` | `PACBayes.FiniteEmpiricalVariance` | Normalized second-order pair-statistic form of empirical variance |

| Declaration | Module | Role |
|---|---|---|
| `finitePopulationVariance_nonneg` | `PACBayes.FiniteEmpiricalVariance` | Population loss variance is nonnegative under a finite PMF |
| `finitePopulationVariance_eq_secondMoment_sub_riskSq` | `PACBayes.FiniteEmpiricalVariance` | Identifies population loss variance with the second moment minus squared risk |
| `finitePopulationRisk_mem_Icc_of_bounded` | `PACBayes.FiniteEmpiricalVariance` | Places the population risk of a finite `[0,1]` loss in `[0,1]` |
| `finitePopulationVariance_le_quarter` | `PACBayes.FiniteEmpiricalVariance` | Gives the universal `1/4` population-variance bound for finite `[0,1]` losses |
| `finiteEmpiricalVariance_nonneg` | `PACBayes.FiniteEmpiricalVariance` | Bessel-corrected empirical loss variance is nonnegative for sample size at least two |
| `orderedOffDiagonalSquaredDifference_eq_two_mul_card_mul_centeredSum` | `PACBayes.FiniteEmpiricalVariance` | Equates the ordered off-diagonal square-difference sum with twice the sample size times the centered sum of squares |
| `finiteEmpiricalVariance_eq_pairwise` | `PACBayes.FiniteEmpiricalVariance` | Exact second-order pair-statistic representation of Bessel empirical variance |
| `orderedOffDiagonalSquaredDifference_le` | `PACBayes.FiniteEmpiricalVariance` | Bounds the ordered pair numerator for samples in `[0,1]` |
| `finiteEmpiricalVariance_le_card_div_pred_mul_empiricalRisk` | `PACBayes.FiniteEmpiricalVariance` | Source-facing self-bound `V_n <= n/(n-1) * Rhat_n` for `[0,1]` losses |
| `finiteEmpiricalVariance_le_half` | `PACBayes.FiniteEmpiricalVariance` | Universal `1/2` bound for Bessel empirical variance of a finite `[0,1]` sample |
| `finiteProductSampleWeight_pairExpectation` | `PACBayes.FiniteEmpiricalVariance` | Two distinct coordinates of the finite IID product sample have the product marginal |
| `finitePairVarianceKernelExpectation_eq_populationVariance` | `PACBayes.FiniteEmpiricalVariance` | The independent-pair half squared-difference kernel has expectation equal to population variance |
| `finiteProductSampleWeight_pairSquaredDifferenceExpectation_eq` | `PACBayes.FiniteEmpiricalVariance` | Expected squared loss difference across two distinct IID coordinates is twice the population variance |
| `finiteEmpiricalVariance_unbiased_finiteProduct` | `PACBayes.FiniteEmpiricalVariance` | End-to-end finite-IID unbiasedness of the per-hypothesis Bessel empirical loss variance |
| `average_perm_pairCatalog_eq_sampleVarianceBessel` | `PACBayes.FiniteEmpiricalVarianceMatching` | Averaging any fixed nonempty catalog of distinct coordinate pairs over all permutations recovers Bessel sample variance |
| `finitePairBlock_factorization` | `PACBayes.FiniteEmpiricalVarianceMatching` | Factors the finite-product expectation of a product over disjoint pair blocks into independent two-coordinate expectations |
| `average_perm_finiteCanonicalPairMean_eq_sampleVarianceBessel` | `PACBayes.FiniteEmpiricalVarianceMatching` | Identifies the permutation average of the canonical random-matching statistic with Bessel sample variance |
| `finiteEmpiricalVariance_lowerTailMGF_randomMatching` | `PACBayes.FiniteEmpiricalVarianceMGF` | Random-matching and finite-Jensen lower-tail MGF bound, with the exact disjoint-pair count in its coefficient |
| `finiteEmpiricalVariance_lowerTailMGF_tolstikhinSeldin` | `PACBayes.FiniteEmpiricalVarianceMGF` | All-`n >= 2` source-normalized finite-IID empirical-variance MGF inequality |
| `finiteEmpiricalVariance_normalizedLowerTailMGF_le_one` | `PACBayes.FiniteEmpiricalVarianceMGF` | Moves the deterministic variance penalty inside the exponential to obtain the normalized moment used by change of measure |
| `finiteEmpiricalVariance_expectedPriorBernsteinExpMoment_le_one` | `PACBayes.FiniteEmpiricalVariancePACBayes` | Averages the normalized per-hypothesis empirical-variance moment under a finite prior |
| `finiteEmpiricalVariancePACBayes_badEventMass_le_delta` | `PACBayes.FiniteEmpiricalVariancePACBayes` | Bounds one fixed-sample, fixed-tilt exceptional set by `delta`; the event is shared by every finite posterior |
| `posteriorPopulationVariance_le_empiricalVariance_of_not_mem` | `PACBayes.FiniteEmpiricalVariancePACBayes` | Outside the shared event, bounds the posterior average of per-hypothesis population variances by the corresponding empirical average and KL-confidence penalty |
| `boundedLoss_oneCoordinateDeviationMGF_le` | `PACBayes.FiniteBoundedLossBernstein` | One-coordinate population-variance Bernstein MGF for arbitrary finite `[0,1]` losses |
| `boundedLoss_product_normalizedMGF_le_one` | `PACBayes.FiniteBoundedLossBernstein` | Normalized finite-IID population-risk deviation MGF with exact `1 - lambda/(3n)` denominator |
| `finiteBoundedLossBernstein_badEventMass_le_delta` | `PACBayes.FiniteBoundedLossBernstein` | Bounds the separate fixed-`lambda` population-risk bad event by its declared risk budget |
| `boundedLoss_posteriorRisk_le_populationVariance_of_not_mem` | `PACBayes.FiniteBoundedLossBernstein` | Outside the risk event, bounds every posterior risk gap by KL complexity and posterior-averaged population variance |
| `finiteEmpiricalBernsteinRisk_badEventMass_le` | `PACBayes.FiniteEmpiricalBernsteinRisk` | Bounds the union of variance and risk bad events by `deltaVariance + deltaRisk` without independence |
| `posteriorRisk_le_empiricalRisk_add_empiricalVariance_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinRisk` | Final fixed-parameter observable empirical-Bernstein risk bound simultaneous over every finite posterior |
| `finiteWeightedUnionBound_sum_le_of_exists_mem` | `Probability.FiniteUnionBound` | Plain-sum finite weighted union bound stated through an existential membership cover, avoiding decidable-instance reconciliation |
| `finiteEmpiricalVarianceWeightedCatalogBadSamples` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Finite union of empirical-variance bad sets with separately weighted variance budgets |
| `finiteEmpiricalVariance_mem_weightedCatalog_iff` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Membership in the variance catalog is equivalent to membership in one fixed-tilt event |
| `finiteEmpiricalVariance_not_mem_weightedCatalog_iff` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | A sample is outside the variance catalog exactly when it is outside every fixed-tilt event |
| `finiteEmpiricalVarianceFixedTiltBadSamples_subset_weightedCatalog` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Every fixed empirical-variance tilt event is contained in the catalog event |
| `finiteEmpiricalVariance_weightedCatalog_badEventMass_le_delta` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Weighted union bound for the finite empirical-variance tilt catalog |
| `finiteEmpiricalVariance_posteriorGap_le_weightedCatalog_of_not_mem` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Unrearranged posterior-uniform variance gap bound for every catalog entry |
| `posteriorPopulationVariance_le_empiricalVariance_weightedCatalog_of_not_mem` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Rearranged observable variance certificate for every catalog entry and posterior |
| `posteriorPopulationVariance_le_empiricalVariance_weightedCatalog_selected_of_not_mem` | `PACBayes.FiniteEmpiricalVarianceTiltCatalog` | Valid sample- and posterior-dependent selection from the finite variance-tilt catalog |
| `finiteBoundedLossBernsteinWeightedCatalogBadSamples` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Finite union of population-risk bad sets with separately weighted risk budgets |
| `finiteBoundedLossBernstein_mem_weightedCatalog_iff` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Membership in the risk catalog is equivalent to membership in one fixed-lambda event |
| `finiteBoundedLossBernstein_not_mem_weightedCatalog_iff` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | A sample is outside the risk catalog exactly when it is outside every fixed-lambda event |
| `finiteEmpiricalBernsteinRiskWeightedCatalogBadSamples` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | One exceptional set joining the variance and risk catalogs |
| `finiteBoundedLossBernstein_weightedCatalog_badEventMass_le_delta` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Weighted union bound for the finite population-risk tilt catalog |
| `finiteEmpiricalBernsteinRisk_weightedCatalog_badEventMass_le` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Combined catalog mass bound `deltaVariance + deltaRisk` without a Cartesian-pair confidence charge |
| `posteriorRisk_le_empiricalRisk_add_empiricalVariance_weightedCatalog_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Observable risk bound simultaneous over every pair of predeclared variance and risk tilts |
| `posteriorRisk_le_empiricalRisk_add_empiricalVariance_weightedCatalog_selected_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinRiskCatalog` | Valid sample- and posterior-dependent selection from separate finite variance and risk catalogs |

## Finite exponential tilting

| Declaration | Module | Role |
|---|---|---|
| `finiteExponentialTiltNormalizer` | `PACBayes.FiniteExponentialTilt` | Finite partition sum for an arbitrary exponential score under a base weight function |
| `finiteExponentialTiltPMF` | `PACBayes.FiniteExponentialTilt` | Base weight function reweighted by an exponential score and divided by its partition sum |
| `boundedLossTiltScore` | `PACBayes.FiniteBoundedLossExponentialTilt` | Lower-tail score `-t * ell i z` for a finite bounded loss |
| `finiteBoundedLossTiltNormalizer` | `PACBayes.FiniteBoundedLossExponentialTilt` | Partition sum for the specialized lower-tail bounded-loss tilt |
| `finiteBoundedLossTiltPMF` | `PACBayes.FiniteBoundedLossExponentialTilt` | Finite PMF obtained by reweighting with `exp (-t * ell i z)` |
| `finiteJointMeanVarianceKappa` | `PACBayes.FiniteJointMeanVarianceMGF` | Linear-minus-quadratic variance coefficient in the fixed-sample joint mean/Bessel-variance exponential moment |
| `finiteJointMeanVarianceScore` | `PACBayes.FiniteJointMeanVariancePACBayes` | Per-hypothesis normalized fixed-sample joint mean/empirical-variance score |
| `finiteJointMeanVariancePriorMoment` | `PACBayes.FiniteJointMeanVariancePACBayes` | Prior moment of the joint score at one sample and one catalog pair |
| `finiteJointMeanVarianceMasterMixture` | `PACBayes.FiniteJointMeanVariancePACBayes` | Prior-and-catalog master mixture over the weighted per-entry prior score moments |
| `finiteJointMeanVarianceCatalogBadSamples` | `PACBayes.FiniteJointMeanVariancePACBayes` | Single catalog bad-sample set thresholding the master mixture at `1 / delta` |
| `countableJointMeanVarianceMasterMixture` | `PACBayes.CountableJointMeanVariancePACBayes` | `Nat`-indexed weighted mixture of the fixed-sample prior score moments |
| `countableJointMeanVarianceCatalogBadSamples` | `PACBayes.CountableJointMeanVariancePACBayes` | Support-aware countable-catalog bad-sample set containing every product-law null sample |
| `finiteJointMeanVariancePsi` | `PACBayes.FiniteJointMeanVarianceResidual` | Bennett coefficient in the retained population-variance residual |
| `finiteJointMeanVarianceResidualRate` | `PACBayes.FiniteJointMeanVarianceResidual` | Transported population-variance coefficient per observation |
| `finiteJointMeanVarianceResidual` | `PACBayes.FiniteJointMeanVarianceResidual` | Retained logarithmic population-variance residual per observation |
| `finiteJointMeanVarianceXi` | `PACBayes.FiniteJointMeanVarianceResidual` | Exact three-branch maximum of the retained residual on the bounded-loss variance interval |
| `finiteEmpiricalBernsteinTiltOfScale` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Mean tilt `s / (1 + 2s)` attached to a declared empirical-Bernstein scale |
| `finiteEmpiricalBernsteinEtaOfScale` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Rational variance tilt `s² / (2(1 + 2s))` satisfying the checked balance condition for `0 < s ≤ 2` |
| `finiteEmpiricalBernsteinDyadicScale` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Predeclared dyadic scale `2 / 2^j` used by the finite optimizer catalog |
| `finiteEmpiricalBernsteinGridDepth` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Canonical catalog depth `clog 2 n` for the closed-form endpoint |
| `finiteEmpiricalBernsteinSqrtBadSamples` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | One bad-sample set for the canonical logarithmic scale grid |

| Declaration | Module | Role |
|---|---|---|
| `finiteExponentialTiltNormalizer_pos` | `PACBayes.FiniteExponentialTilt` | The finite exponential-tilt normalizer is positive under any PMF, without a full-support assumption |
| `finiteExponentialTiltPMF_isPMF` | `PACBayes.FiniteExponentialTilt` | Normalizing an exponential tilt of a finite PMF produces another PMF |
| `finiteExponentialTiltPMF_mul_normalizer` | `PACBayes.FiniteExponentialTilt` | Pointwise cancellation recovers the unnormalized exponential weight |
| `finiteExponentialTilt_changeOfMeasure` | `PACBayes.FiniteExponentialTilt` | Exact one-coordinate finite change-of-measure identity for arbitrary observables |
| `finiteProductSampleWeight_mul_exp_sum_eq` | `PACBayes.FiniteExponentialTiltProduct` | Pointwise identity relating the base product weight, the summed exponential score, and the tilted product weight |
| `finiteProductExponentialTilt_changeOfMeasure` | `PACBayes.FiniteExponentialTiltProduct` | Exact finite-product exponential change-of-measure identity for arbitrary sample functionals |
| `finiteBoundedLossTiltPMF_isPMF` | `PACBayes.FiniteBoundedLossExponentialTilt` | The specialized lower-tail bounded-loss tilt is a PMF without a full-support assumption |
| `finiteBoundedLossTilt_changeOfMeasure` | `PACBayes.FiniteBoundedLossExponentialTilt` | One-coordinate lower-tail loss change of measure, specialized from the generic identity |
| `finiteBoundedLossTiltProduct_changeOfMeasure` | `PACBayes.FiniteBoundedLossExponentialTilt` | Finite-product lower-tail loss change of measure, specialized from the generic identity |
| `finiteBoundedLossTiltNormalizer_le_one` | `PACBayes.FiniteBoundedLossExponentialTilt` | The partition sum of a nonnegative bounded-loss lower-tail tilt is at most one |
| `finiteBoundedLossTilt_exp_neg_mul_le` | `PACBayes.FiniteBoundedLossExponentialTilt` | Pointwise density comparison `exp (-t) * p z <= q_t z` for losses in `[0,1]` |
| `finiteWeightedSquaredError_eq_populationVariance_add_sq` | `PACBayes.FiniteBoundedLossExponentialTilt` | Exact finite-PMF squared-error decomposition around an arbitrary center |
| `finitePopulationVariance_le_weightedSquaredError` | `PACBayes.FiniteBoundedLossExponentialTilt` | Population risk minimizes the finite-PMF weighted squared error |
| `finitePopulationVariance_mul_exp_neg_le_tilted` | `PACBayes.FiniteBoundedLossExponentialTilt` | Tilted population variance is at least `exp (-t)` times the base population variance |
| `finiteBoundedLoss_centeredBennettNormalizer_le` | `PACBayes.FiniteBoundedLossExponentialTilt` | Retained-affine-factor Bennett bound for the centered lower-tail loss score |
| `finiteJointMeanVarianceKappa_nonneg_of_eta_mul_card_le` | `PACBayes.FiniteJointMeanVarianceMGF` | Nonnegativity of the joint variance coefficient on the exact range η × n ≤ 2 × (n − 1) |
| `finiteBoundedLossTilt_negativeEmpiricalVarianceMGF_le` | `PACBayes.FiniteJointMeanVarianceMGF` | Negative Bessel empirical-variance moment bound under the lower-tail tilted finite PMF |
| `finiteJointMeanVarianceMGF_le` | `PACBayes.FiniteJointMeanVarianceMGF` | Unnormalized fixed-sample joint lower-tail mean and Bessel empirical-variance exponential-moment bound |
| `finiteJointMeanVariance_normalizedMGF_le_one` | `PACBayes.FiniteJointMeanVarianceMGF` | Normalized fixed-sample joint score has finite-product expectation at most one |
| `finiteJointMeanVariance_priorMoment_expectation_le_one` | `PACBayes.FiniteJointMeanVariancePACBayes` | Prior score moment has finite-product expectation at most one |
| `finiteJointMeanVariance_masterMixture_expectation_le_one` | `PACBayes.FiniteJointMeanVariancePACBayes` | Master mixture expectation is at most the total catalog weight, hence at most one |
| `finiteJointMeanVariance_catalogBadSamples_mass_le_delta` | `PACBayes.FiniteJointMeanVariancePACBayes` | The single catalog bad set has product-law mass at most `delta` |
| `finiteJointMeanVariance_priorMoment_le_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Outside the one event, each entry keeps its prior moment at most `1 / (delta * w c)` |
| `finiteJointMeanVariance_posteriorScore_le_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | One-KL Donsker-Varadhan score bound for every posterior and entry on the good event |
| `finiteJointMeanVariance_posteriorGap_le_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Raw retained-variance posterior inequality with the Bennett log at the posterior-averaged variance |
| `finiteJointMeanVariance_posteriorGap_div_le_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Division form of the retained-variance inequality for a strictly positive mean tilt |
| `finiteJointMeanVariance_posteriorGap_le_selected_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Selector endpoint: the catalog entry may depend on the sample and the posterior |
| `finiteJointMeanVariance_posteriorGap_div_le_selected_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Division form of the selector endpoint for all-positive mean tilts |
| `finiteJointMeanVariance_logResidual_nonpos_of_balance` | `PACBayes.FiniteJointMeanVariancePACBayes` | Zero-residual coefficient balance absorbs the retained Bennett logarithm at every nonnegative variance |
| `finiteJointMeanVariance_posteriorRisk_le_empiricalRisk_add_empiricalVariance_zeroResidual_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Explicit one-KL empirical-Bernstein posterior-risk bound for one balanced catalog entry |
| `finiteJointMeanVariance_posteriorRisk_le_empiricalRisk_add_empiricalVariance_zeroResidual_selected_of_not_mem` | `PACBayes.FiniteJointMeanVariancePACBayes` | Sample- and posterior-dependent selector form of the zero-residual risk bound |
| `finiteJointMeanVariancePsi_nonneg` | `PACBayes.FiniteJointMeanVarianceResidual` | Nonnegativity of the Bennett residual coefficient for every real tilt |
| `finiteJointMeanVarianceResidualRate_nonneg` | `PACBayes.FiniteJointMeanVarianceResidual` | Nonnegativity of the transported residual rate under a nonnegative joint MGF coefficient |
| `finiteJointMeanVarianceXi_eq_zero_of_ge` | `PACBayes.FiniteJointMeanVarianceResidual` | Closed form of the zero-maximizer residual branch |
| `finiteJointMeanVarianceXi_eq_quarter_of_lt_of_le` | `PACBayes.FiniteJointMeanVarianceResidual` | Closed form of the endpoint-at-one-quarter residual branch |
| `finiteJointMeanVarianceXi_eq_interior_of_lt` | `PACBayes.FiniteJointMeanVarianceResidual` | Closed form of the interior-stationary-point residual branch |
| `finiteJointMeanVarianceResidual_le_xi` | `PACBayes.FiniteJointMeanVarianceResidual` | The piecewise residual formula bounds every variance in `[0, 1/4]` |
| `finiteJointMeanVarianceXi_attained` | `PACBayes.FiniteJointMeanVarianceResidual` | A branchwise maximizer attains the residual envelope on `[0, 1/4]` |
| `finiteJointMeanVarianceXi_isGreatest` | `PACBayes.FiniteJointMeanVarianceResidual` | The piecewise formula is the exact greatest retained residual on `[0, 1/4]` |
| `finiteJointMeanVarianceXi_nonneg` | `PACBayes.FiniteJointMeanVarianceResidual` | Nonnegativity of the exact residual maximum |
| `posteriorAverage_finitePopulationVariance_mem_Icc` | `PACBayes.FiniteJointMeanVarianceResidual` | Posterior-averaged bounded-loss population variance remains in `[0, 1/4]` |
| `finiteJointMeanVariance_posteriorRisk_le_with_xi_of_not_mem` | `PACBayes.FiniteJointMeanVarianceResidual` | One-event one-KL empirical-Bernstein posterior-risk bound with the exact residual penalty |
| `finiteJointMeanVariance_posteriorRisk_le_with_xi_selected_of_not_mem` | `PACBayes.FiniteJointMeanVarianceResidual` | Sample- and posterior-dependent selector form of the exact-residual risk bound |
| `finiteJointMeanVariance_balance_of_tilt` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | The explicit rational variance tilt absorbs the joint Bennett residual for `0 ≤ t ≤ 2/5` |
| `finiteJointMeanVariance_balance_of_scale` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Every declared scale `0 < s ≤ 2` produces an admissible zero-residual joint pair |
| `finiteEmpiricalBernsteinScale_badSamples_mass_le_delta` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | One shared finite-scale event has product-law mass at most `delta` |
| `finiteEmpiricalBernstein_posteriorRisk_le_scale_selected_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Exact scale-form one-event bound `Rhat + L/(sn) + 2L/n + (s/2)Vhat` with post-sample posterior and scale selection |
| `exists_dyadicScale_optimizer_bound` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | A concrete finite dyadic grid approximates the continuous scale optimizer by `(5/4) * sqrt(2AV) + A/2` |
| `finiteEmpiricalBernsteinDyadic_posteriorRisk_le_sqrt_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Direct square-root-plus-linear posterior bound for a finite dyadic grid reaching the optimizer |
| `finiteEmpiricalBernsteinGridDepth_coverage` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | The fixed depth `clog 2 n` automatically reaches every posterior's empirical-variance optimizer scale |
| `finiteEmpiricalBernsteinSqrt_badSamples_mass_le_delta` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | The canonical logarithmic-grid exceptional set has product-law mass at most `delta` |
| `finiteEmpiricalBernsteinSqrt_posteriorRisk_le_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinSqrt` | Closed-form one-KL empirical-Bernstein PAC-Bayes bound with explicit `5/4` square-root and `5/2` linear constants |
| `countableJointMeanVarianceMasterMixture_nonneg` | `PACBayes.CountableJointMeanVariancePACBayes` | Nonnegativity of the countable master mixture under nonnegative weights |
| `countableJointMeanVariance_weightedPriorMoments_summable_of_sampleWeight_pos` | `PACBayes.CountableJointMeanVariancePACBayes` | Summability of the weighted prior-moment series on every positive-product-mass sample |
| `countableJointMeanVariance_masterMixture_expectation_le_weightTsum` | `PACBayes.CountableJointMeanVariancePACBayes` | Expected countable master mixture is at most the total `tsum` of catalog weights |
| `countableJointMeanVariance_masterMixture_expectation_le_one` | `PACBayes.CountableJointMeanVariancePACBayes` | A normalized countable catalog has master-mixture expectation at most one |
| `countableJointMeanVariance_not_mem_catalogBadSamples_iff` | `PACBayes.CountableJointMeanVariancePACBayes` | A good sample has positive product mass and master mixture below `1 / delta` |
| `countableJointMeanVariance_catalogBadSamples_mass_le_delta` | `PACBayes.CountableJointMeanVariancePACBayes` | The support-aware countable-catalog bad set has product-law mass at most `delta` |
| `countableJointMeanVariance_priorMoment_le_of_not_mem` | `PACBayes.CountableJointMeanVariancePACBayes` | Outside one countable event, every entry keeps its prior moment within its positive weight share |
| `countableJointMeanVariance_posteriorScore_le_of_not_mem` | `PACBayes.CountableJointMeanVariancePosterior` | Every finite-hypothesis posterior and `Nat`-indexed catalog entry obey the Donsker--Varadhan score bound on the shared event |
| `countableJointMeanVariance_posteriorGap_le_of_not_mem` | `PACBayes.CountableJointMeanVariancePosterior` | Raw retained-variance posterior-gap inequality for every entry of the predeclared countable tilt-pair catalog |
| `countableJointMeanVariance_posteriorRisk_le_with_xi_of_not_mem` | `PACBayes.CountableJointMeanVariancePosterior` | Exact-residual posterior-risk bound for a positive-tilt entry on the same fixed-sample event |
| `countableJointMeanVariance_posteriorRisk_le_with_xi_selected_of_not_mem` | `PACBayes.CountableJointMeanVariancePosterior` | Sample- and finite-posterior-dependent natural-index selector with one shared event and one KL term |

## Reverse-epoch and all-sample-size empirical-Bernstein PAC-Bayes

| Declaration | Module | Role |
|---|---|---|
| `prefixBesselVariance_ae_eq_condExp` | `PACBayes.FiniteEmpiricalVarianceReverse` | Identifies the shorter-prefix Bessel variance with the conditional expectation of the next-prefix variance under the reverse exchangeable filtration |
| `reverseBesselProcess_martingale` | `PACBayes.FiniteEmpiricalVarianceReverseMartingale` | Packages prefix Bessel variances as a finite reverse martingale |
| `reverseJointMeanVarianceEpochExponentialProcess_submartingale` | `PACBayes.FiniteJointMeanVarianceReverse` | Exponentiates the reverse joint mean/Bessel-variance score into the nonnegative submartingale used by the epoch maximal argument |
| `reverseJointMeanVarianceEpochAnyPosteriorFailure_mass_le_delta` | `PACBayes.FiniteJointMeanVarianceReversePACBayes` | Bounds one finite reverse-epoch event that is simultaneous over every prefix in the epoch and every finite posterior |
| `reverseJointMeanVarianceEpoch_posteriorRisk_prefix_lt_of_not_mem` | `PACBayes.FiniteJointMeanVarianceReversePACBayes` | Gives the retained-variance posterior-risk inequality at every prefix outside the reverse-epoch event |
| `reverseJointMeanVarianceEpochCatalogAnyPosteriorFailure_mass_le_delta` | `PACBayes.FiniteJointMeanVarianceReverseCatalog` | Mixes a predeclared finite tilt catalog inside one reverse-epoch maximal event of mass at most `delta` |
| `reverseJointMeanVarianceEpochCatalog_posteriorRisk_prefix_lt_selected_of_not_mem` | `PACBayes.FiniteJointMeanVarianceReverseCatalog` | Permits prefix-, sample-, and posterior-dependent selection from the fixed reverse-epoch tilt catalog |
| `finiteEmpiricalBernsteinReverseSqrtFailure_mass_le_delta` | `PACBayes.FiniteEmpiricalBernsteinReverseSqrt` | Bounds the canonical dyadic-scale reverse-epoch exceptional event by `delta` |
| `finiteEmpiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem` | `PACBayes.FiniteEmpiricalBernsteinReverseSqrt` | Closed-form empirical-Bernstein posterior-risk bound at every prefix in one finite reverse epoch |
| `measurePreserving_natSamplePrefix` | `PACBayes.InfiniteProductMeasureBridge` | Shows that a finite prefix of the infinite IID product stream has the corresponding finite product law |
| `natPrefix_iUnion_mass_le` | `PACBayes.InfiniteProductMeasureBridge` | Pulls countably many finite-prefix failure sets to the infinite product space and sums their mass budgets |
| `infiniteEmpiricalBernsteinComplexity` | `PACBayes.InfiniteEmpiricalBernsteinStitch` | One-KL complexity with the telescoping dyadic-epoch confidence penalty at sample size `n` |
| `infiniteEmpiricalBernsteinReverseSqrtFailure_mass_le_delta` | `PACBayes.InfiniteEmpiricalBernsteinStitch` | The single stitched infinite-path exceptional event has mass at most `delta` |
| `infiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem` | `PACBayes.InfiniteEmpiricalBernsteinStitch` | Outside the stitched event, the displayed `5/2` square-root plus `5` linear bound holds at each `n >= 2` for every finite posterior |
| `exists_infiniteEmpiricalBernstein_event` | `PACBayes.InfiniteEmpiricalBernsteinStitch` | Researcher-facing one-event theorem simultaneous over all sample sizes `n >= 2` and all posterior PMFs on the fixed finite hypothesis type |
| `continuousPriorMixture_submartingale` | `PACBayes.TimeUniformContinuousPACBayes` | Integrates a prior-a.e. family of submartingales over an arbitrary probability prior under explicit product-integrability obligations |
| `continuousReverseJointMeanVarianceEpochPriorMixture_submartingale_of_measurable_bounded` | `PACBayes.ContinuousJointMeanVarianceReversePACBayes` | Derives the continuous-prior reverse joint mean/Bessel-variance mixture submartingale from measurable bounded losses |
| `continuousReverseJointMeanVarianceEpochBadPaths_mass_le_delta_of_measurable_bounded` | `PACBayes.ContinuousJointMeanVarianceReversePACBayes` | Bounds the continuous-prior reverse-epoch maximal event without assuming an integrated MGF or crossing bound |
| `continuousReverseJointMeanVarianceEpochCatalogBadPaths_mass_le_delta` | `PACBayes.ContinuousJointMeanVarianceReverseCatalog` | Places a predeclared finite tilt catalog inside one continuous-prior reverse-epoch event of mass at most `delta` |
| `continuousReverseJointMeanVarianceEpochCatalog_posteriorRisk_prefix_lt_selected_of_not_mem` | `PACBayes.ContinuousJointMeanVarianceReverseCatalog` | Permits prefix-, path-, and posterior-dependent selection from the fixed tilt catalog for every admissible posterior measure |
| `continuousEmpiricalBernsteinReverseSqrtFailure_mass_le_delta` | `PACBayes.ContinuousEmpiricalBernsteinReverseSqrt` | Bounds the canonical continuous-prior dyadic-scale reverse-epoch event by `delta` |
| `continuousEmpiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem` | `PACBayes.ContinuousEmpiricalBernsteinReverseSqrt` | Gives the closed-form `5/4`, `5/2` empirical-Bernstein bound at every prefix for every absolutely continuous posterior with integrable log-likelihood ratio |
| `continuousInfiniteEmpiricalBernsteinComplexity` | `PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch` | Measure-KL complexity with the telescoping dyadic-epoch confidence penalty at sample size `n` |
| `continuousInfiniteEmpiricalBernsteinReverseSqrtFailure_mass_le_delta` | `PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch` | The posterior-independent continuous-prior event on the infinite IID path space has mass at most `delta` |
| `continuousInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem` | `PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch` | Outside the stitched event, the `5/2` square-root plus `5` linear bound holds at each `n >= 2` for every admissible posterior measure |
| `exists_continuousInfiniteEmpiricalBernstein_event` | `PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch` | Researcher-facing one-event theorem simultaneous over all `n >= 2` and all admissible posterior measures on an arbitrary measurable hypothesis space |
| `integral_pi_le_one_of_finiteAlphabet` | `PACBayes.GeneralObservationTransfer` | Carries a moment bound proved for every finite observation type to IID draws from any probability measure, when the integrand is continuous in the first two loss moments and the observed loss values |
| `empiricalVariance_lowerTailMGF_tolstikhinSeldin` | `PACBayes.GeneralObservationVarianceMGF` | Lower-tail moment bound for the Bessel sample variance of a measurable `[0,1]` loss under any observation law, with the `n^2 / (2(n-1))` coefficient |
| `reverseBesselProcess_martingale_of_measurable_bounded` | `PACBayes.GeneralObservationVarianceReverseEpoch` | Prefix Bessel variances form a reverse martingale for IID draws from any probability measure |
| `reverseBesselEpoch_crossing_mass_le_delta_of_measurable_bounded` | `PACBayes.GeneralObservationVarianceReverseEpoch` | Bounds by `delta` the mass of the event that the exponentiated reverse Bessel score crosses its threshold inside one epoch |
| `jointMeanVarianceScore_expectation_le_one` | `PACBayes.GeneralObservationJointMeanVarianceMGF` | The exponentiated joint mean and empirical-variance score has expectation at most one for every `n >= 2` under any observation law |
| `reverseJointMeanVarianceEpoch_crossing_mass_le_delta_of_measurable_bounded` | `PACBayes.GeneralObservationJointMeanVarianceReverseEpoch` | Epoch crossing bound for the joint mean and variance score of one hypothesis under any observation law |
| `reverseJointMeanVariancePriorMixture_submartingale` | `PACBayes.GeneralObservationReversePACBayes` | Under joint measurability of the loss, the prior mixture of exponentiated joint scores is a reverse submartingale |
| `reverseJointMeanVarianceBadPaths_mass_le_delta` | `PACBayes.GeneralObservationReversePACBayes` | Bounds by `delta` the mass of the posterior-independent crossing event of the prior mixture inside one epoch |
| `reverseJointMeanVariance_posteriorRisk_prefix_lt_of_not_mem` | `PACBayes.GeneralObservationReversePACBayes` | Outside the crossing event, the fixed-tilt posterior-risk bound holds at every prefix of the epoch for every absolutely continuous posterior with integrable log-likelihood ratio |
| `empiricalBernsteinReverseSqrtFailure_mass_le_delta` | `PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt` | Bounds the dyadic-scale reverse-epoch event for a general observation law by `delta` |
| `empiricalBernsteinReverseSqrt_posteriorRisk_prefix_lt_of_not_mem` | `PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt` | Gives the closed-form `5/4`, `5/2` empirical-Bernstein bound at every prefix of one epoch for a general observation law |
| `generalInfiniteEmpiricalBernsteinFailure_mass_le_delta` | `PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch` | Bounds by `delta` the mass of the stitched posterior-independent event on the infinite IID path space of any probability measure |
| `generalInfiniteEmpiricalBernsteinFailure_compl_nonempty` | `PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch` | For `delta < 1` the stitched event is not the whole path space |
| `generalInfiniteEmpiricalBernstein_posteriorRisk_lt_n_of_not_mem` | `PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch` | Outside the stitched event, every admissible posterior measure satisfies the `5/2` square-root plus `5` linear bound at each `n >= 2` |
| `exists_generalInfiniteEmpiricalBernstein_event` | `PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch` | One-event theorem simultaneous over all `n >= 2` and all admissible posterior measures, for IID observations from any probability measure on a measurable space and a jointly measurable `[0,1]` loss |
| `exists_continuousInfiniteEmpiricalBernstein_event_of_general` | `PACBayes.GeneralObservationFiniteReduction` | Derives the statement of `exists_continuousInfiniteEmpiricalBernstein_event` from the general-observation theorem applied to the measure of a finite mass function |
| `exists_finiteHypothesisEmpiricalBernstein_event` | `PACBayes.GeneralObservationFiniteHypothesis` | Finite-sum form for a finite hypothesis class under a general observation law: one event for all `n >= 2` and every posterior mass function, with the finite KL term |
| `exists_selectedHypothesisEmpiricalBernstein_event` | `PACBayes.GeneralObservationFiniteHypothesis` | One event bounds the risk of every hypothesis at every `n >= 2`, so a hypothesis chosen after looking at the data pays `-log (prior i)` |
| `exists_uniformSelectedHypothesisEmpiricalBernstein_event` | `PACBayes.GeneralObservationFiniteHypothesis` | Under the uniform prior on `K` hypotheses, a hypothesis chosen after looking at the data pays `log K` |
| `toReal_klDiv_gibbsPosterior` | `PACBayes.GeneralObservationGibbsPosterior` | KL divergence of the Gibbs posterior from the prior: `-lam` times the Gibbs mean of the empirical risk, minus the log partition function |
| `gibbsPosterior_freeEnergy_le` | `PACBayes.GeneralObservationGibbsPosterior` | The Gibbs posterior minimizes `lam * Rhat_n + KL` over posteriors that are absolutely continuous with respect to the prior with integrable log-likelihood ratio |
| `exists_gibbsPosteriorEmpiricalBernstein_event` | `PACBayes.GeneralObservationGibbsPosterior` | All-sample-size empirical-Bernstein bound for the Gibbs posterior under a general observation law; the temperature may depend on the path and on `n` |
| `exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg` | `PACBayes.GeneralObservationGibbsPosterior` | Gibbs bound with no divergence term: for `0 <= lam` the complexity is `lam` plus the confidence term |
| `condExp_coord_prefixFiltration` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | Under the product law, the conditional mean of a function of observation `k` given the first `k` observations is its mean |
| `exists_generalForwardFixedTiltEmpiricalBernstein_event` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | Forward bound at one tilt for iid observations from a general law: every `n >= 2`, every admissible posterior, confidence term `log(1/delta)` |
| `exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | One-tilt forward bound with the posterior-averaged Bessel variance plus `(2 + log n)/(4n)` |
| `exists_generalForwardEmpiricalBernstein_event` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | Forward bound with a countable catalog of tilts; the tilt may be chosen after looking at the data |
| `exists_generalForwardEmpiricalBernstein_event_closedForm` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | Catalog forward bound with the posterior-averaged Bessel variance |
| `exists_generalForwardSelectedTiltEmpiricalBernstein_event` | `PACBayes.GeneralObservationForwardEmpiricalBernstein` | Forward bound with the tilt selected from the geometric catalog: width `(5/2) sqrt(2 A (V + (2 + log n)/(4n))/n) + 2A/n` at every `n >= 4`, with `A = KL + log((r+2)(r+3)/delta)` and `r = Nat.log 4 n` |

## Conditional sub-Gamma extractor

| Declaration | Module | Role |
|---|---|---|
| `bennett_taylor_bound` | `Concentration.SubGamma.BennettBound` | Pointwise Bennett Taylor bound for bounded increments in the regime `b * λ < 3` |
| `integrable_exp_mul_of_bounded` | `Concentration.SubGamma.BoundedExpIntegrable` | Bounded real increments have integrable exponential tilts under a finite measure |
| `condExp_mul_bounded_left` | `Concentration.SubGamma.CondExpProduct` | Pulls a bounded measurable factor through conditional expectation under the stated integrability hypotheses |
| `condJensen_real` | `Concentration.SubGamma.CondJensen` | Conditional Jensen inequality for real-valued conditional expectations |
| `cond_markov_of_nonneg` | `Concentration.SubGamma.CondMarkov` | Conditional Markov-style inequality for nonnegative real functions |
| `condExp_sq_eq_condVar_of_centered` | `Concentration.SubGamma.CondVarianceFromSquare` | Under conditional centering, the conditional second moment is the conditional variance proxy |
| `condSubGammaMGF_of_bounded_centered_condVariance` | `Concentration.SubGamma.Extractor` | Boundedness, conditional centering, and a conditional second-moment proxy imply a conditional sub-Gamma MGF bound |

## Anytime-valid confidence sequences

| Declaration | Module | Role |
|---|---|---|
| `condExp_mixture_swap` | `AnytimeValid.MixtureCS` | Conditional-expectation swap for the mixture exponential process |
| `mixture_is_supermartingale` | `AnytimeValid.MixtureCS` | Mixture of sub-Gamma exponential processes is a nonnegative supermartingale |
| `atTop_time_uniform_confidence_sequence_subGamma_mixture` | `AnytimeValid.MixtureCS` | Time-uniform mixture confidence sequence from the sub-Gamma exponential supermartingale |
| `subGamma_stitched_boundary_supermartingale` | `AnytimeValid.OptimizedLambdaCS` | Stitched-over-`λ` sub-Gamma exponential process is a nonnegative supermartingale |
| `stitched_atTop_crossing_bound` | `AnytimeValid.OptimizedLambdaCS` | Ville crossing bound for the stitched sub-Gamma boundary |
| `optimized_lambda_confidence_sequence_subGamma` | `AnytimeValid.OptimizedLambdaCS` | Optimized-`λ` sub-Gamma confidence sequence with the stitched boundary |
| `subGammaLogLogWidth_loglog_rate` | `AnytimeValid.OptimizedLambdaCS` | Concrete positivity and closed-form shape receipt at `n = 16`, `δ = 1/2`; no asymptotic-rate conclusion |
| `subGammaLogLogWidth_eq_boundary_optTilt` | `AnytimeValid.OptimizedLambdaCS` | The closed-form log-log width equals the sub-Gamma boundary at the per-time optimal tilt |
| `optimized_lambda_two_sided_confidence_sequence` | `AnytimeValid.OptimizedLambdaCS` | Two-sided finite-grid time-uniform crossing boundary via the `X`/`-X` transfer |
| `optimized_lambda_two_sided_closed_form_pointwise` | `AnytimeValid.OptimizedLambdaCS` | Closed-form pointwise interval-width form of the two-sided optimized-`λ` confidence sequence |
| `fixedGrid_logLog_bridge_forces_exact_boundary` | `AnytimeValid.OptimizedLambdaCS` | Obstruction: a fixed finite-grid all-time closed-form bridge forces the grid to attain the exact per-time optimal boundary |
| `eProcess_typeI_control` | `AnytimeValid.EProcess` | Safe-testing Type-I control: an e-process rejection event has mass at most the level `α` over the Ville maximal inequality |
| `eProcess_product_of_supermartingale` | `AnytimeValid.EProcess` | Product constructor for e-processes under an explicit product-supermartingale premise |
| `eProcess_optionalContinuation` | `AnytimeValid.EProcess` | Optional continuation: the stopped value of an e-process keeps integral at most one |
| `selectedWeightedScore_expectation_le_one` | `AnytimeValid.SelectionCost` | A predeclared-weight correction preserves expectation at most one for an arbitrary observation-dependent selector over a finite nonnegative score catalog |
| `simultaneous_kraft_upperTail_mass_le_alpha` | `AnytimeValid.SelectionCost` | Finite simultaneous tail control under reciprocal corrections satisfying the Kraft budget |
| `diagonalSpike_selectedCoefficient_safe_iff` | `AnytimeValid.SelectionCost` | Exact diagonal-witness characterization: coefficient-corrected selection is safe exactly when the coefficient sum is at most one |
| `diagonalSpike_scalarCorrection_safe_iff_card_le` | `AnytimeValid.SelectionCost` | A common positive correction is safe on the diagonal witness exactly when it is at least the catalog cardinality |
| `diagonalSpike_logCorrection_ge_logCard` | `AnytimeValid.SelectionCost` | The safe common correction pays at least `log \|I\|` on the log scale for the checked diagonal witness |
| `exists_small_weight_on_dyadicBlock` | `AnytimeValid.AllocationLogLog` | Every inclusive block `[N,2N]` of a nonnegative countable allocation contains an atom no larger than `1/(N+1)` |
| `frequently_geometricEpoch_loglogCost` | `AnytimeValid.AllocationLogLog` | Positive summable epoch weights pay an explicit iterated-logarithm cost along an unbounded geometric-epoch subsequence |
| `polynomialEpochWeight_hasSum` | `AnytimeValid.AllocationLogLog` | The telescoping polynomial epoch allocation has total mass exactly one |
| `polynomialGeometricEpoch_log_cost` | `AnytimeValid.AllocationLogLog` | Exact logarithmic price of the polynomial allocation at geometric epoch times |
| `fairSign_tendstoInDistribution_gaussian` | `AnytimeValid.UniversalBoundaryLowerBound` | Fair-sign normalized sums converge in distribution to the standard Gaussian |
| `fairSign_ae_frequently_sum_gt_mul_sqrt` | `AnytimeValid.UniversalBoundaryLowerBound` | The fair-sign walk exceeds every fixed nonnegative multiple of `sqrt n` infinitely often almost surely |
| `fairSign_anytimeBoundary_frequently_ge_mul_sqrt` | `AnytimeValid.UniversalBoundaryLowerBound` | Every valid deterministic one-sided fair-sign anytime boundary exceeds every fixed nonnegative `sqrt n` multiple infinitely often |
| `fairSign_anytimeBoundary_eventually_ge_sqrt` | `AnytimeValid.UniversalBoundaryLowerBound` | Gaussian-tail anti-concentration forces an eventual fixed-constant `sqrt n` boundary floor |
| `fairSign_anytimeBoundary_limsup_ge_one_of_upperLIL` | `AnytimeValid.UniversalBoundaryLowerBound` | Conditional reduction from the explicit still-open fair-sign upper-LIL premise to the sharp constant-one limsup floor |
| `bettingWealth_supermartingale` | `AnytimeValid.BettingCS` | Betting wealth from predictable bets under the conditional-mean null is a nonnegative supermartingale |
| `betting_time_uniform_confidence_sequence` | `AnytimeValid.BettingCS` | Countable-time Ville confidence sequence for the betting wealth e-process |
| `betting_confidence_sequence_of_condMean` | `AnytimeValid.BettingCS` | End-to-end betting confidence sequence for a bounded mean from predictable bets and the conditional-mean null |
| `aggregateWealth_eq_finiteExpertMixtureWealth` | `AnytimeValid.ComputablePredictableBettingMixture` | The wealth of the executable finite wealth-weighted master equals the fixed-prior mixture of supplied expert wealths at every time and path |
| `wealthWeightedBet_eProcess_of_positive_factors` | `AnytimeValid.ComputablePredictableBettingMixture` | Positive prior weights, legal predictable expert bets, and positive factors make the executable master wealth an e-process |
| `aggregate_logWealth_regret_le` | `AnytimeValid.ComputablePredictableBettingMixture` | The finite master competes in log wealth with every positive-prior supplied strategy, paying its explicit log prior-weight cost |
| `countableSleepingMixtureWealth_eq_tsum` | `AnytimeValid.CountableSleepingPredictableBettingMixture` | The finite active-prefix plus closed-form sleeping tail equals the literal real infinite mixture at every time and path |
| `countableSleepingMasterBet_eProcess` | `AnytimeValid.CountableSleepingPredictableBettingMixture` | The exact countable sleeping-expert master is an e-process under legal predictable bets and nonnegative factors |
| `countableSleepingMaster_logWealth_regret_le` | `AnytimeValid.CountableSleepingPredictableBettingMixture` | The master competes with every expert after activation, with the explicit dyadic atom cost |
| `literalDyadicEpochWeight_not_summable` | `AnytimeValid.DyadicEpochCS` | Obstruction: the literal harmonic dyadic-epoch weights are not summable, ruling out the naive all-`n` epoch mixture |
| `pSeriesDyadicEpochWeight_summable` | `AnytimeValid.DyadicEpochCS` | The redirected p-series dyadic-epoch weights are summable, recovering a finite epoch-capital budget |
| `pSeriesDyadicEpochWeight_zero_unitPenalty` | `AnytimeValid.DyadicEpochCS` | The concrete unit-capital stitching penalty for the first p-series epoch is `log 2` |
| `countableWeightedSupermartingale_tsum` | `AnytimeValid.DyadicEpochCS` | Weighted countable sums of real supermartingales are supermartingales under the domination hypothesis, the countable analogue of `supermartingale_finset_sum` |
| `dyadicEpochMixture_supermartingale` | `AnytimeValid.DyadicEpochCS` | The p-series dyadic-epoch mixture of stitched sub-Gamma exponential processes is a nonnegative supermartingale |
| `subGammaLogLogWidth_add_stitchingPenalty` | `AnytimeValid.DyadicEpochCS` | The all-`n` dyadic-epoch boundary is the log-log width plus the explicit per-epoch stitching penalty |
| `dyadic_epoch_confidence_sequence_subGamma` | `AnytimeValid.DyadicEpochCS` | One-sided all-`n` dyadic-epoch sub-Gamma confidence sequence with the explicit grid budget |
| `dyadic_epoch_two_sided_confidence_sequence` | `AnytimeValid.DyadicEpochCS` | Two-sided all-`n` dyadic-epoch confidence sequence via the `X`/`-X` transfer and the explicit stitching penalty |
| `polynomialStitchedLILFailure_mass_le` | `AnytimeValid.PolynomialStitchedLIL` | The countable union of polynomially allocated fixed-tilt geometric-epoch failures has mass at most `delta`; this confidence allocation is not itself an e-process |
| `exists_polynomialStitchedLIL_explicit_event` | `AnytimeValid.PolynomialStitchedLIL` | One event controls every `n >= 4` with the explicit actual-time constant-factor boundary from the polynomially allocated fixed-tilt geometric stitch; the construction is not itself an e-process |
| `polynomialStitchedLIL_explicit_measurable_event` | `AnytimeValid.PolynomialStitchedLIL` | The canonical measurable event has probability at least `1 - delta` and simultaneously controls the explicit polynomial stitched boundary for every `n >= 4` |

## Forward empirical-Bernstein and PAC-Bayes

| Declaration | Module | Role |
|---|---|---|
| `forwardEmpiricalBernsteinPsi_le_quadratic` | `AnytimeValid.ForwardBesselProcess` | For `0 <= lam < 1`, bounds the forward empirical-Bernstein cumulant by `lam^2 / (2 * (1 - lam))`; the sharp queue slice uses it to certify the fixed `1/16` and `1/64` tilt costs |
| `forwardPredictableQuadratic_le_hybrid_bessel` | `AnytimeValid.ForwardBesselProcess` | Bounds the predictable squared-residual penalty by the smaller of two checked Bessel envelopes for every bounded path and `n >= 2` |
| `forwardEmpiricalBernsteinLowerProcess_eProcess_of_bounded` | `AnytimeValid.ForwardBesselProcess` | Packages the actual lower-tail predictable-residual exponential process as an e-process under boundedness, adaptedness, and the conditional-mean model |
| `forwardPredictableTiltMeanEmpiricalBernsteinProcess_eProcess_of_bounded` | `AnytimeValid.ForwardPredictableTiltEmpiricalBernstein` | Allows the empirical-Bernstein tilt to vary predictably with time and the observed past while preserving the e-process property when `0 <= lambda_k <= L < 1` under the bounded conditional-mean model |
| `forwardPredictableTiltMeanEmpiricalBernstein_typeI_control` | `AnytimeValid.ForwardPredictableTiltEmpiricalBernstein` | Under the same predictable range `0 <= lambda_k <= L < 1`, controls the probability that the process crosses `1 / alpha` at any time up to an arbitrary finite horizon by `alpha` |
| `forwardEmpiricalBernsteinLowerBesselEnvelope_le_lowerProcess` | `AnytimeValid.ForwardBesselProcess` | Makes the stochastic distinction explicit: the hybrid Bessel exponential expression is a pointwise lower envelope of the actual e-process |
| `exists_forwardEmpiricalBernsteinLowerTiltCatalog_event` | `AnytimeValid.ForwardBesselProcess` | One atTop event controls every `n >= 2` and every atom of a predeclared finite positive tilt catalog |
| `forwardBesselPACBayesMasterProcess_eProcess_of_bounded` | `PACBayes.ForwardBesselPACBayes` | Mixes the actual predictable-residual processes over finite full-support hypothesis and tilt priors into one e-process |
| `forwardBesselPACBayesExceptionalEvent_mass_le_delta` | `PACBayes.ForwardBesselPACBayes` | Bounds the outer mass of the single master crossing event by `delta` |
| `forwardBesselPACBayes_selected_of_not_mem` | `PACBayes.ForwardBesselPACBayes` | Allows path-, time-, and posterior-dependent selection of a declared tilt atom, with one hypothesis KL and the atom log-weight penalty |
| `exists_forwardBesselPACBayes_event` | `PACBayes.ForwardBesselPACBayes` | One-event capstone simultaneous over every `n >= 2`, posterior PMF, and declared finite tilt atom |
| `countableForwardBesselPACBayesMasterProcess_eProcess_of_bounded` | `PACBayes.ForwardBesselPACBayesCountable` | Proves that the normalized positive `Nat`-indexed mixture of finite-hypothesis predictable-residual components is one e-process |
| `exists_countableForwardBesselPACBayes_event` | `PACBayes.ForwardBesselPACBayesCountable` | One outer-mass event controls every `n >= 2`, finite posterior PMF, and atom of a predeclared positive normalized countable tilt catalog |
| `exists_geometricForwardBesselPACBayes_allTime_vanishing_event` | `PACBayes.ForwardBesselPACBayesCountable` | Uses the polynomial-weight geometric catalog and explicit sample-size selector to obtain simultaneous validity and an exact selected boundary tending to zero |
| `klDiv_modelStrategyProductPrior` | `PACBayes.ForwardPredictableStrategyPACBayes` | Decomposes the KL of a factorized model--strategy posterior against the product prior into separate model and strategy KL terms |
| `exists_forwardPredictableStrategyPACBayes_normalized_selected_event` | `PACBayes.ForwardPredictableStrategyPACBayes` | Allows an arbitrary joint finite model--strategy posterior to depend on the observed path and reporting time on one common event |
| `exists_forwardPredictableStrategyPACBayes_factorized_normalized_selected_event` | `PACBayes.ForwardPredictableStrategyPACBayes` | Specializes to path-selected factorized posteriors and displays the model and strategy selection costs separately |
| `exists_forwardPredictableStrategyPACBayes_shared_constantMean_factorized_ordinaryRisk_event` | `PACBayes.ForwardPredictableStrategyPACBayes` | Returns an ordinary posterior-averaged conditional-risk bound for every finite model and shared predictable-strategy posterior, with separate KL charges |
| `countableForwardPredictableStrategyPACBayesMasterProcess_eProcess_of_bounded` | `PACBayes.ForwardPredictableStrategyPACBayesCountable` | Forms one e-process from a fixed normalized countable catalog of legal predictable tilt strategies and a finite model prior |
| `exists_countableForwardPredictableStrategyPACBayes_event` | `PACBayes.ForwardPredictableStrategyPACBayesCountable` | One event supports ordinary conditional-risk bounds for every declared predictable strategy atom, finite model posterior, and time with positive accumulated exposure |
| `exists_countableForwardPredictableStrategyPACBayesFinitePrefixOracle_event` | `PACBayes.ForwardPredictableStrategyPACBayesCountable` | Allows exact post-data minimization over any declared finite prefix while retaining the single countable master event and explicit atom-weight cost |
| `growingPrefixForwardBesselPACBayesBoundary_le_LILEnvelope` | `PACBayes.ForwardBesselPACBayesOracle` | Bounds the selected exact observable hybrid-Bessel boundary by an explicit square-root LIL-order envelope |
| `growingPrefixForwardBesselPACBayesBoundary_tendsto_zero` | `PACBayes.ForwardBesselPACBayesOracle` | Proves the selected exact boundary tends to zero for arbitrary time-varying finite posterior PMFs |
| `exists_growingPrefixForwardBesselPACBayesOracle_event` | `PACBayes.ForwardBesselPACBayesOracle` | One event combines path-selected finite posteriors, exact growing-prefix tilt minimization, an ordinary unweighted conditional-mean bound, the LIL-order envelope, and vanishing width |
| `countableContinuousForwardPredictableMeanBesselMasterProcess_eProcess` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable` | Forms one real-`tsum` e-process from a positive normalized countable tilt catalog and a probability prior on an arbitrary measurable hypothesis space |
| `exists_countableContinuousForwardPredictableMeanBesselPACBayes_event` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable` | One outer-mass event controls every `n >= 2`, declared countable tilt atom, and eligible continuous posterior measure |
| `continuousGrowingPrefixForwardBesselPACBayesBoundary_le_LILEnvelope` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle` | Bounds the exact selected continuous-posterior boundary by an observable LIL-order envelope |
| `continuousGrowingPrefixForwardBesselPACBayesBoundary_tendsto_zero` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle` | Proves vanishing selected width under absolute continuity, log-density integrability, and the displayed posterior-KL growth condition |
| `exists_continuousGrowingPrefixForwardBesselPACBayesOracle_event` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle` | One event supports path- and time-selected continuous posteriors, exact growing-prefix tilt minimization, ordinary conditional-mean control, and the conditional vanishing conclusion |
| `iidObservedLoss_condExp_eq_populationRisk` | `PACBayes.ForwardBesselPACBayesIID` | Derives the per-hypothesis conditional mean from the natural-filtration IID bounded-loss model |
| `exists_forwardIIDBesselPACBayes_event` | `PACBayes.ForwardBesselPACBayesIID` | IID risk-facing capstone with the same all-time, all-posterior, all-atom common event |
| `exists_continuousForwardPredictableMeanBesselPACBayes_event` | `PACBayes.ContinuousForwardPredictableMeanBesselPACBayes` | One outer-mass event over an arbitrary measurable hypothesis space controls every `n >= 2`, eligible posterior measure, and atom of a finite predeclared tilt prior |

## Time-uniform PAC-Bayes

| Declaration | Module | Role |
|---|---|---|
| `scorePriorMixtureProcess` | `PACBayes.TimeUniformScorePACBayes` | Finite prior-weighted mixture of exponentiated hypothesis scores |
| `timeUniformScorePACBayesAnyPosteriorFailure` | `PACBayes.TimeUniformScorePACBayes` | Common failure event existentially quantifying over every natural time and finite posterior PMF |

| Declaration | Module | Role |
|---|---|---|
| `pacBayesPriorMixture_supermartingale` | `PACBayes.TimeUniformPACBayes` | Prior mixture of per-hypothesis fixed-tilt exponential processes is a nonnegative supermartingale |
| `timeUniformPACBayes_crossing_bound` | `PACBayes.TimeUniformPACBayes` | Ville crossing bound for the prior-mixture process over all times |
| `timeUniformPACBayes_bound` | `PACBayes.TimeUniformPACBayes` | Process-level time-uniform PAC-Bayes bound: with probability at least `1 - δ`, the posterior running mean of the abstract martingale-difference process stays under the `cgf`/KL/`log(1/δ)` boundary for every `n ≥ 1` |
| `pacBayesPriorTiltMixtureProcess` | `PACBayes.TimeUniformTiltMixture` | Finite normalized outer mixture of fixed-tilt PAC-Bayes prior-mixture processes |
| `pacBayesPriorTiltMixtureProcess_nonneg` | `PACBayes.TimeUniformTiltMixture` | Pointwise nonnegativity of the finite hypothesis--tilt master under PMF priors |
| `pacBayesPriorTiltMixtureProcess_zero` | `PACBayes.TimeUniformTiltMixture` | The normalized finite hypothesis--tilt master starts at one |
| `pacBayesPriorTiltMixture_supermartingale` | `PACBayes.TimeUniformTiltMixture` | Finite positive weighted mixture of fixed-tilt prior processes is a nonnegative supermartingale |
| `pacBayesPriorTiltMixture_eProcess` | `PACBayes.TimeUniformTiltMixture` | Packages the normalized finite hypothesis--tilt master as an e-process |
| `pacBayesPriorTiltMixture_optionalContinuation` | `PACBayes.TimeUniformTiltMixture` | Bounded stopping preserves the master process integral bound |
| `timeUniformPACBayesTiltMixtureAnyPosteriorUpperFailure` | `PACBayes.TimeUniformTiltMixture` | Common all-time failure set over every finite posterior PMF and declared tilt atom |
| `timeUniformPACBayes_tiltMixture_crossing_bound` | `PACBayes.TimeUniformTiltMixture` | One Ville crossing bounds the outer mass of the finite master crossing event |
| `timeUniformPACBayesTiltMixtureAnyPosteriorUpperFailure_subset_crossing` | `PACBayes.TimeUniformTiltMixture` | Any posterior/tilt boundary failure forces the weighted master to cross `1 / δ` |
| `timeUniformPACBayes_tiltMixture_allPosteriors_bound` | `PACBayes.TimeUniformTiltMixture` | One outer-mass event controls every positive time, posterior PMF, and declared finite tilt atom |
| `timeUniformPACBayes_tiltMixture_allPosteriors_of_not_mem` | `PACBayes.TimeUniformTiltMixture` | Outside the common event, every posterior and declared atom obeys the selected-weight boundary |
| `timeUniformPACBayes_tiltMixture_selected_of_not_mem` | `PACBayes.TimeUniformTiltMixture` | Path- and posterior-dependent selection of one predeclared tilt atom with one hypothesis KL and `log(1/(δ w_j))` |
| `timeUniformIIDPACBayesTiltMixtureAnyPosteriorUpperFailure` | `PACBayes.TimeUniformIIDTiltMixture` | Finite-IID risk-facing failure set existentially quantifying over declared tilts, finite posterior PMFs, and positive times |
| `timeUniformIIDPACBayesTiltMixtureMeasurableExceptionalEvent` | `PACBayes.TimeUniformIIDTiltMixture` | Measurable hull of the finite-IID weighted-tilt failure set |
| `timeUniformIIDPACBayesTiltMixtureMeasurableExceptionalEvent_measurable` | `PACBayes.TimeUniformIIDTiltMixture` | Measurability of the canonical finite-IID exceptional event |
| `timeUniformIIDPACBayesTiltMixtureAnyPosteriorUpperFailure_subset_measurableExceptionalEvent` | `PACBayes.TimeUniformIIDTiltMixture` | Every raw finite-IID weighted-tilt failure lies in the measurable exceptional event |
| `timeUniformIIDPACBayesTiltMixtureAnyPosteriorUpperFailure_subset_processFailure` | `PACBayes.TimeUniformIIDTiltMixture` | Embeds the IID risk-facing failure set into the generic weighted master-process failure set |
| `timeUniformIIDPACBayes_tiltMixture_allPosteriors_bound` | `PACBayes.TimeUniformIIDTiltMixture` | Finite-IID outer-mass bound simultaneous over all positive times, finite posterior PMFs, and declared tilt atoms |
| `timeUniformIIDPACBayes_tiltMixture_measurableExceptionalEvent_spec` | `PACBayes.TimeUniformIIDTiltMixture` | One measurable finite-IID exceptional event contains every failure and has mass at most `delta` |
| `timeUniformIIDPACBayes_tiltMixture_allPosteriors_of_not_mem_measurableExceptionalEvent` | `PACBayes.TimeUniformIIDTiltMixture` | Outside the measurable event, all positive times, finite posterior PMFs, and declared tilts obey the weighted boundary |
| `timeUniformIIDPACBayes_tiltMixture_selected_of_not_mem_measurableExceptionalEvent` | `PACBayes.TimeUniformIIDTiltMixture` | Path- and posterior-dependent selection of one predeclared tilt atom on the same finite-IID measurable event |
| `scorePriorMixture_eProcess` | `PACBayes.TimeUniformScorePACBayes` | A full-support finite prior mixture of exponentiated score e-processes is an e-process |
| `timeUniformScorePACBayesAnyPosteriorFailure_subset_crossing` | `PACBayes.TimeUniformScorePACBayes` | Any all-time/all-posterior score failure forces the common prior-mixture e-process to cross `1 / δ` |
| `timeUniformScorePACBayes_allPosteriors_bound` | `PACBayes.TimeUniformScorePACBayes` | Generic finite-hypothesis compiler: one Ville event controls every time and every posterior through pathwise Donsker--Varadhan |
| `posteriorTarget_le_of_not_mem_timeUniformScorePACBayesFailure` | `PACBayes.TimeUniformScorePACBayes` | Outside the common failure event, a deterministic pointwise regret term transfers the posterior score bound to a posterior target |
| `timeUniformIIDPACBayes_allPosteriors_bound` | `PACBayes.TimeUniformIID` | End-to-end finite-class i.i.d. bounded-loss theorem, simultaneous over all posterior PMFs at every positive sample time |
| `timeUniformIIDPACBayes_grid_allPosteriors_bound` | `PACBayes.TimeUniformIIDGrid` | Finite-class i.i.d. theorem with a fixed finite grid of data-dependent tilt choices, simultaneous over all posterior PMFs |
| `timeUniformContinuousPACBayes_bound` | `PACBayes.TimeUniformContinuousPACBayes` | Process-level time-uniform PAC-Bayes theorem on an arbitrary measurable hypothesis space for a fixed prior and posterior |
| `sphericalGaussianMeasure_klDiv_toReal_eq` | `PACBayes.GaussianMeasureKL` | Measure-theoretic KL between finite-dimensional spherical Gaussian laws equals its explicit closed form |
| `timeUniformSphericalGaussianPACBayes_bound` | `PACBayes.TimeUniformGaussianPACBayes` | Process-level time-uniform PAC-Bayes theorem specialized to a fixed finite-dimensional spherical-Gaussian prior/posterior pair |
| `timeUniformIIDGaussianPACBayes_bound` | `PACBayes.IIDContinuousGaussian` | End-to-end i.i.d. bounded-loss theorem over a continuous finite-dimensional hypothesis space with explicit spherical-Gaussian KL |
| `fairBoolGaussianPACBayesFailure_mass_ge_twoPowNegHundred` | `PACBayes.IIDContinuousGaussian` | Explicit positive-mass witness: the first-100-true cylinder has probability `2⁻¹⁰⁰` and lies inside the worked Gaussian PAC-Bayes failure event |
| `fairBoolThreshold_endToEnd_certificate` | `PACBayes.IIDContinuousGaussian` | Stochastic fair-Bernoulli product-stream instance with a checked nonconstant Gaussian-threshold loss, exact population risk `1/2`, evaluated penalty `54/275`, and a positive-probability failure cylinder, without a tightness claim |
| `timeUniformIIDGaussianPACBayes_grid_bound` | `PACBayes.IIDContinuousGaussianGrid` | Simultaneous time-uniform i.i.d. bound for a finite catalog of fixed spherical-Gaussian posterior/tilt pairs, with entrywise confidence budgets summed explicitly |
| `timeUniformIIDGaussianPACBayes_selected_bound` | `PACBayes.IIDContinuousGaussianGrid` | Data-dependent selector corollary for an arbitrary choice from the fixed finite Gaussian posterior/tilt catalog |
| `fairBoolThreshold_twoGaussianGrid_certificate` | `PACBayes.IIDContinuousGaussianGrid` | Stochastic two-entry certificate for `N(0,1)` at tilt `1/2` and `N(1,1)` at tilt `1/4`, with total failure budget `exp(-1)` |
| `fairBoolThreshold_twoGaussianSelected_certificate` | `PACBayes.IIDContinuousGaussianGrid` | The worked two-entry fair-Bernoulli catalog remains valid for every sample-dependent Boolean selector |

## Prefix-dependent trajectory semantics

| Declaration | Module | Role |
|---|---|---|
| `map_trajectory_next` | `StochasticDynamics.TrajectoryRisk` | Identifies the next-coordinate law of a trajectory continuation with the probability kernel selected by its complete finite prefix |
| `observedTrajectoryScore_condExp` | `StochasticDynamics.TrajectoryRisk` | Derives the exact prefix-conditional expectation of an arbitrary fixed `[0,1]` prefix/next-state score under the generated finite-state path law |
| `trajectoryRiskInnovation_incrementAdapted` | `StochasticDynamics.TrajectoryRisk` | Shows that observed score minus prefix-conditional risk is measurable at the next filtration level |
| `abs_trajectoryRiskInnovation_le_one` | `StochasticDynamics.TrajectoryRisk` | Bounds the centered innovation in absolute value by one for `[0,1]` scores |
| `trajectoryRiskInnovation_condExp_eq_zero` | `StochasticDynamics.TrajectoryRisk` | Proves conditional centering from the trajectory law rather than assuming a martingale-difference property |
| `trajectoryRiskInnovation_condSecondMoment_le_one_fourth` | `StochasticDynamics.TrajectoryRisk` | Gives the universal `1/4` conditional second-moment bound for the centered `[0,1]` score |
| `trajectoryMeasure_prefixKernel_eq_markovPathMeasure` | `StochasticDynamics.TrajectoryRisk` | Identifies the existing finite Markov path measure as a definitional specialization of the prefix-dependent trajectory measure |
| `trajectoryRiskInnovation_markovSquaredTrajectoryScore` | `StochasticDynamics.TrajectoryRisk` | Identifies the existing Markov squared-loss innovation as a definitional specialization of the general trajectory innovation |
| `pathSquaredLoss_condExp_via_trajectory` | `StochasticDynamics.TrajectoryRisk` | Recovers the existing homogeneous-Markov squared-loss conditional-expectation statement from the prefix-dependent semantic theorem |
| `JointlyStronglyMeasurableTrajectoryScore` | `StochasticDynamics.MeasurableTrajectoryRisk` | Requires a trajectory score to be jointly strongly measurable in the complete prefix and next state on an arbitrary measurable state space |
| `observedTrajectoryScore_condExp_of_joint` | `StochasticDynamics.MeasurableTrajectoryRisk` | Derives the exact prefix-conditional score expectation for deterministic-start arbitrary-state full-prefix kernels |
| `trajectoryRiskInnovation_condExp_eq_zero_of_joint` | `StochasticDynamics.MeasurableTrajectoryRisk` | Proves conditional centering of the arbitrary-state trajectory innovation from the generated path law |
| `trajectoryRiskInnovation_condSecondMoment_le_one_fourth_of_joint` | `StochasticDynamics.MeasurableTrajectoryRisk` | Derives the sharp universal `1/4` conditional second-moment proxy without a finite-state assumption |

The first layer is finite-state. The separate measurable layer permits an
arbitrary measurable state space under a supplied jointly strongly measurable
score contract and retains a deterministic initial state. This section is a
path-semantics and conditional-expectation bridge. It does
not itself provide a confidence event, concentration inequality, PAC-Bayes
bound, controlled-process theorem, policy-optimization theorem, or
optional-stopping result.

## Finite controlled trajectory semantics

| Declaration | Module | Role |
|---|---|---|
| `controlledContinuationPMF_apply` | `StochasticDynamics.ControlledTrajectory` | Expands the behavior-policy/environment continuation mass into its action and outcome factors |
| `conditionalTrajectoryRisk_controlledNormalizedImportanceScore` | `StochasticDynamics.ControlledTrajectory` | Identifies the normalized behavior-law conditional risk with the declared target-policy transition risk under overlap |
| `controlledObservedImportanceScore_condExp` | `StochasticDynamics.ControlledTrajectory` | Proves the exact filtration-conditional mean of the observed normalized one-step importance score |
| `controlledObservedImportanceScore_incrementAdapted` | `StochasticDynamics.ControlledTrajectory` | Shows the importance-weighted observation is measurable at the next filtration level |
| `controlledTargetConditionalMean_stronglyAdapted` | `StochasticDynamics.ControlledTrajectory` | Shows the target-policy transition mean is predictable from the completed prefix |
| `controlledImportanceCatalog_predictableMean_interfaces` | `StochasticDynamics.ControlledTrajectory` | Packages the boundedness, adaptedness, predictable mean, and conditional-expectation interfaces for a finite predeclared target-policy catalog |

These statements are under the behavior trajectory law and concern encountered
one-step target-policy transition risk. They do not identify target-law state
occupancy or stationary target-policy value, and do not construct a
full-trajectory off-policy estimator.

## Stationary target-policy off-policy evaluation

| Declaration | Module | Role |
|---|---|---|
| `targetPolicyPotentialMean_eq_inducedKernel` | `StochasticDynamics.StationaryTargetPolicyOPE` | Identifies the action/outcome potential mean with expectation under the target-policy-induced state kernel |
| `targetPolicyPoissonControlledScore_mem_Icc` | `StochasticDynamics.StationaryTargetPolicyOPE` | Keeps the unweighted Poisson-corrected transition score in `[0,1]` under the supplied score and span bounds |
| `stationaryTargetPolicyPredictableMean_eq` | `StochasticDynamics.StationaryTargetPolicyOPE` | Rewrites the behavior-law predictable mean as the affine normalization of stationary target-policy risk |
| `stationaryTargetPolicyObservedScore_condExp` | `StochasticDynamics.StationaryTargetPolicyOPE` | Proves the exact behavior-law conditional mean for the observed OPE score |
| `posteriorAverage_forwardPrefixMean_stationaryTargetPolicyPredictableMean` | `StochasticDynamics.StationaryTargetPolicyOPE` | Identifies the posterior prefix mean with the affine posterior stationary target-policy risk |
| `exists_stationaryTargetPolicyOPE_event` | `StochasticDynamics.StationaryTargetPolicyOPE` | One outer event controls every `n >= 2`, posterior PMF, and finite declared tilt atom |
| `stationaryTargetPolicyOPE_selected_of_simultaneous` | `StochasticDynamics.StationaryTargetPolicyOPE` | Pointwise path/time/posterior-dependent posterior and tilt substitution into the simultaneous event, without a selected-process claim |

The environment, behavior propensities, invariant PMFs, exact bounded Poisson
potentials, overlap, and ratio cap are inputs. This section uses one-step action
importance ratios and does not establish target-occupancy change of measure,
learn nuisance quantities, or handle unknown dynamics.

## Approximate-Poisson stationary target-policy off-policy evaluation

| Declaration | Module | Role |
|---|---|---|
| `stationaryTargetPolicyPredictableMean_eq_drift` | `StochasticDynamics.StationaryTargetPolicyOPE` | Exposes the raw behavior-law predictable mean as the normalized target-policy Poisson drift at the current observed state, before any exact-Poisson flattening |
| `stationaryTargetPolicyPosteriorResidualAverage` | `StochasticDynamics.StationaryTargetPolicyApproximateOPE` | Averages the true induced-kernel approximate-Poisson residual over the first `n` encountered states and a posterior PMF |
| `posteriorAverage_forwardPrefixMean_stationaryTargetPolicyPredictableMean_approximate` | `StochasticDynamics.StationaryTargetPolicyApproximateOPE` | Identifies the posterior predictable-mean prefix average with `(posterior stationary risk + posterior residual average + B) / (C * (1 + 2 * B))` |
| `neg_stationaryTargetPolicyPosteriorResidualAverage_le` | `StochasticDynamics.StationaryTargetPolicyApproximateOPE` | Converts a fixed pointwise absolute residual envelope into exactly `posteriorAverage posterior residualEnvelope`, with no extra importance-ratio, span, horizon, or factor-two multiplier |
| `exists_stationaryApproximateTargetPolicyOPE_signedResidual_event` | `StochasticDynamics.StationaryTargetPolicyApproximateOPE` | Leaves the encountered signed residual average explicit on one event simultaneous over path, finite tilt atom, posterior PMF, and time, so a second simultaneous event may certify a pathwise residual bound without fixing that bound before the OPE event |
| `exists_stationaryApproximateTargetPolicyOPE_event` | `StochasticDynamics.StationaryTargetPolicyApproximateOPE` | Under true induced-kernel invariance and fixed nuisance inputs, one outer event gives every `n >= 2`, posterior PMF, and declared finite tilt atom the existing target-policy OPE boundary plus `posteriorAverage posterior residualEnvelope` |
| `stationaryTargetPolicyFixedRangeOPEBoundary` | `StochasticDynamics.StationaryTargetPolicyFixedRangeOPE` | Defines the non-variance-adaptive target-policy OPE boundary with deterministic fixed-range correction `lambda / (8 * (1 - lambda / 3))` |
| `exists_stationaryApproximateTargetPolicyFixedRangeOPE_signedResidual_event` | `StochasticDynamics.StationaryTargetPolicyFixedRangeOPE` | Gives one fixed-range event simultaneous over positive times, posterior PMFs, and a fixed finite tilt catalog while leaving the encountered signed approximate-Poisson residual explicit |
| `exists_stationaryApproximateTargetPolicyFixedRangeOPE_event` | `StochasticDynamics.StationaryTargetPolicyFixedRangeOPE` | Converts the signed-residual fixed-range event to a supplied pointwise residual envelope, with no empirical-variance term |

The environment `P`, behavior policy `beta`, target-policy catalog `pi`,
invariant PMFs, potentials, and pointwise residual envelopes are fixed before
the event. The theorem assumes true induced-kernel invariance, `[0,1]`
transition scores, a common potential-span bound, overlap, a positive
importance-ratio cap, full-support hypothesis and tilt weights, and a positive
failure budget. The empirical-Bernstein variants require positive declared
tilts below one; the fixed-range variants require positive declared tilts below
three. The event is fixed before the realized path `x`, tilt atom, posterior,
and time are quantified, so those choices may be made after observing the path
only within the fixed catalogs and envelope contract. The result does not
construct finite-depth potentials, candidate kernels, transition-confidence events, event
intersections, invariant laws, or data-dependent residual envelopes. It also
does not provide full-trajectory importance sampling or a two-sided confidence
interval.

The fixed-range signed-residual theorem retains the invariant-law premise to
identify the supplied laws as stationary and to match this interface. Its
concentration proof uses the explicit signed-residual identity and does not
otherwise consume that premise.

## Stationary target-policy robust-candidate bridge

| Declaration | Module | Role |
|---|---|---|
| `targetPolicyRowRisk_mem_Icc` | `StochasticDynamics.StationaryTargetPolicyRobustCandidate` | Proves that the nested target-action and next-state PMF average of any `[0,1]` controlled-transition score remains in `[0,1]` |
| `targetPolicyRowScore_mem_Icc` | `StochasticDynamics.StationaryTargetPolicyRobustCandidate` | Transfers the unit-range certificate to the constant-next-state Markov row-score adapter |
| `centered_targetPolicyRowScore_finiteOscillation_le_one` | `StochasticDynamics.StationaryTargetPolicyRobustCandidate` | Supplies the generic centered row-risk oscillation envelope `D = 1` for any reference PMF and any `[0,1]` target-policy score |
| `abs_approximateTargetPolicyPoissonResidual_le_candidateOscillation` | `StochasticDynamics.StationaryTargetPolicyRobustCandidate` | Given an invariant PMF for the true induced target-policy kernel, one target policy shared by the true and candidate environments, a controlled transition score in `[0,1]`, potential span `B`, and a nonnegative uniform action-conditioned environment-row TV radius `etaEnv`, deterministically bounds the true stationary residual by `finiteOscillation(candidate drift) + 2 * ((1 + B) * etaEnv)`; it supplies no confidence event, OPE theorem, or selection license |
| `abs_approximateTargetPolicyPoissonResidual_le_affineDrift` | `StochasticDynamics.StationaryTargetPolicyRobustCandidate` | Given the exact affine decomposition `true drift = candidate drift + coefficient * sensitivity`, oscillation bounds `epsilon` and `L`, and `abs coefficient <= eta`, bounds the stationary residual by `epsilon + L * eta`; it supplies no event or model-family certificate |

## Fixed-candidate finite-depth robust target-policy off-policy evaluation

| Declaration | Module | Role |
|---|---|---|
| `candidateTargetPolicyFiniteDepthPotential` | `StochasticDynamics.StationaryTargetPolicyRobustFiniteDepthOPE` | Constructs the depth-`m` target-policy Poisson potential from a fixed candidate environment and supplied candidate reference PMF, without assuming that reference is invariant |
| `finiteOscillation_targetPolicyPoissonDrift_finiteDepth_le` | `StochasticDynamics.StationaryTargetPolicyRobustFiniteDepthOPE` | Transfers the ordinary finite-depth geometric-decay lemma to the candidate target-policy drift and bounds its oscillation by `alpha^m D` |
| `exists_stationaryRobustCandidateFiniteDepthTargetPolicyOPE_event` | `StochasticDynamics.StationaryTargetPolicyRobustFiniteDepthOPE` | For fixed true and candidate environments, target-policy catalog, candidate references, physical action-row TV radius, oscillation data, and depth, one behavior-law outer event controls every `n >= 2`, posterior PMF, and declared finite tilt atom by the target-policy OPE boundary plus the posterior average of the constant envelope `alpha^m D + 2 (1 + B_m) etaEnv`, which equals that envelope for a posterior PMF |

Here `B_m = finiteDepthPoissonClosedSpanBound alpha D m`. The robust residual
is outside `stationaryTargetPolicyOPEBoundary` and is not multiplied by the
importance-ratio cap `C`. The theorem fixes the candidate environment,
references, contraction and row-TV certificates, and depth before the outer
event; it licenses no empirical transition event, candidate selection,
adaptive depth, or invariant-law construction.

## Same-path empirical-kernel finite-depth target-policy OPE

| Declaration | Module | Role |
|---|---|---|
| `exists_stationaryEmpiricalRobustCandidateFiniteDepthTargetPolicyOPE_event` | `StochasticDynamics.StationaryTargetPolicyEmpiricalFiniteDepthOPE` | Intersects the signed-residual OPE event with empirical transition confidence for the augmented behavior chain; under exact behavior mass `1/2`, every visited augmented row yields a physical action-row budget `2 * etaAug` and the final residual `alpha^m D + 4 (1 + B_m) etaAug`, outside the importance-weighted OPE boundary |

The true and candidate environments, Markov behavior policy, target-policy
catalog, supplied true invariant PMFs, candidate references, contraction and
oscillation certificates, and depth are fixed before the event. The common
event is simultaneous over both declared finite tilt catalogs, posterior PMFs,
and time, with complement mass at most `deltaRisk + deltaTransition`. The
normalized transition certificate requires every augmented source row to be
visited at the displayed horizon. This theorem does not select the candidate
or depth, construct invariant PMFs, certify a named path, or instantiate the
queue-specific contraction, invariant, or numerical certificates.

## Controlled-queue structured persistence confidence

| Declaration | Module | Role |
|---|---|---|
| `refreshEnvironment_apply_toReal` | `Applications.ControlledQueuePersistenceConfidence` | Constructs the arbitrary-parameter physical kernel `(1 - gamma) * Uniform24 + gamma * delta_step` for fixed `gamma in [0,1)` and exposes every real-valued mass |
| `candidateEnvironment_eq_refreshEnvironment` | `Applications.ControlledQueuePersistenceConfidence` | Identifies each of the three generated candidate kernels with its corresponding member of the structured refresh family |
| `persistenceDestinationHit_rowRisk` | `Applications.ControlledQueuePersistenceConfidence` | Proves that the controlled transition hit statistic has row-independent conditional mean `(1 + 23 * gamma) / 24`; a hit can also arise from uniform refresh and is not the persistence indicator itself |
| `exists_persistenceHitConfidence_event` | `Applications.ControlledQueuePersistenceConfidence` | Gives one outer-mass event, for true `gamma` and initial observation fixed beforehand, that controls the direct/complement hit statistic at every declared tilt atom and every `n >= 2` |
| `refreshEnvironment_candidate_rowTV_eq_hitDiscrepancy` | `Applications.ControlledQueuePersistenceConfidence` | Identifies every physical action-row TV distance from the structured true kernel to a generated candidate with the absolute difference of their hit probabilities, equivalently `(23/24) * |gamma - gammaCandidate|` |
| `exists_structuredCandidateTVConfidence_event` | `Applications.ControlledQueuePersistenceConfidence` | Transfers the scalar event to simultaneous physical-row TV budgets for all three candidates; candidate, tilt atom, and time are quantified after the common event |

The true parameter, initial observation, behavior policy, tilt catalog and
weights, and failure budget are fixed before the event. The theorem covers only
the frozen one-parameter refresh family and is not uniform over the true
parameter. It does not test model-family membership or construct an
arbitrary-kernel confidence set, invariant law, Poisson/OPE composition,
measurable selector, frozen-trace membership proof, or numerical OPE endpoint.
Because the statistic has the same conditional mean in every row, this route
does not require the all-source-row visitation premise of the general
4,608-coordinate transition-confidence construction.

## Controlled-queue fixed-range comparator

| Declaration | Module | Role |
|---|---|---|
| `exists_fixedRangePersistenceHitConfidence_event` | `Applications.ControlledQueueFixedRangePersistenceConfidence` | For a true refresh parameter and initial observation fixed beforehand, gives one two-sided persistence-hit event over all positive times with complement outer mass at most the supplied budget |
| `fixedRangeSelectedRiskBoundary` | `Applications.ControlledQueueFixedRangeComparator` | Instantiates the selected controlled-queue risk boundary with the fixed tilt `1/16` and risk budget `1/40`, without an empirical-variance term |
| `fixedRangeStructuredPersistenceBudget` | `Applications.ControlledQueueFixedRangeComparator` | Instantiates the scalar persistence-hit radius with tilt `1/64` and persistence budget `1/40` |
| `fixedRangeStructuredOPEBoundary` | `Applications.ControlledQueueFixedRangeComparator` | Combines the selected fixed-range risk boundary with the checked affine refresh-sensitivity residual |
| `exists_controlledQueueFixedRangeComparator_event` | `Applications.ControlledQueueFixedRangeComparator` | For each fixed true refresh parameter and initial observation, intersects the fixed-range risk and persistence events and controls the selected stationary risk at every positive time on one event of complement outer mass at most `1/20` |

The structural event is pointwise in the fixed true refresh parameter and
initial observation; it is not one event simultaneous over all parameters.
The prospective numerical report row remains `PLANNED_NOT_CHECKED`: there is
no checked trace evaluation, named-path event membership, numerical endpoint,
or proved width comparison with the empirical-Bernstein row.

## Controlled-queue structured adaptive OPE

| Declaration | Module | Role |
|---|---|---|
| `queueCandidateFiniteDepthPotential_span` | `Applications.ControlledQueueStructuredOPE` | Gives each generated candidate and finite depth its own closed Poisson-potential span using that candidate's checked persistence contraction and the universal fixed-Brier row-risk envelope `D = 1` |
| `exists_structuredControlledQueueFiniteCatalogOPE_event` | `Applications.ControlledQueueStructuredOPE` | Allocates risk confidence over an arbitrary finite predeclared candidate--depth catalog, intersects those signed-residual OPE events with scalar persistence confidence on the same path, and permits catalog atom, two tilt atoms, posterior, and time selection inside the common event |
| `queueCandidateDepthWeight_apply` | `Applications.ControlledQueueStructuredOPE` | Checks the fresh uniform `1/21` Lean allocation over all three generated candidates crossed with generated depths `[0,1,2,3,5,8,12]` |
| `queueStructuredTilt_pos` | `Applications.ControlledQueueStructuredOPE` | Binds the admissible generated tilt prefix `[1/16,1/8,1/4,1/2]` and proves positivity; the generated terminal atom `1` is excluded |
| `queueStructuredTilt_lt_one` | `Applications.ControlledQueueStructuredOPE` | Proves every admitted risk and persistence tilt satisfies the strict `< 1` event premise |
| `exists_controlledQueueStructuredAdaptiveOPE_event` | `Applications.ControlledQueueStructuredOPE` | Specializes the adaptive-trajectory risk event to the predeclared 21 candidate--depth atoms, fresh uniform four-tilt allocations, separate `1/40` budgets, and one outer complement of mass at most `1/20` |
| `exists_selectedControlledQueueStructuredAdaptiveOPE_event` | `Applications.ControlledQueueStructuredOPE` | Makes path/time-dependent substitution explicit for candidate--depth atom, risk tilt, persistence tilt, and posterior PMF, all restricted to catalogs fixed before the event |

For selected candidate `c`, depth `m`, and path-dependent scalar physical-row
budget `eta_c`, the added robust term is
`gamma_c^m + 2 * ((1 + B_c,m) * eta_c)`. There is no behavior-probability
conversion, so the coefficient is `2` rather than the `4` in the generic
augmented-row queue specialization. The ratio cap `3/2` stays inside the OPE
boundary and does not multiply this residual.

The true `gamma`, initial observation, catalogs, weights, tilts, and confidence
budgets are fixed before the event. This is pointwise structured
refresh-family inference, not a family-membership test or arbitrary-kernel
certificate. The supports are bound to generated tables, while the uniform
`1/21` and `1/4` weights are fresh checked Lean allocations. The stationary
laws are chosen finite invariant witnesses; no arbitrary-`gamma` uniqueness is
claimed. The selectors are pointwise substitutions, not a measurable selected
process or selected e-process. The theorem does not license a path-fitted
candidate, depth, potential, or causal predictor; prove named-path membership
or random-initial coverage; or provide a prospective numerical endpoint or
matched baseline comparison.

## Controlled-queue refresh sensitivity and fixed sharp OPE

| Declaration | Module | Role |
|---|---|---|
| `refreshTargetPolicyPoissonDriftSensitivity` | `Applications.ControlledQueueRefreshSensitivity` | Defines the exact target-policy Poisson-drift slope in the observable persistence-hit coordinate, including the `24/23` conversion from the latent refresh parameter |
| `targetPolicyPoissonDrift_refresh_sub_candidate_eq` | `Applications.ControlledQueueRefreshSensitivity` | Identifies true refresh-family drift minus generated-candidate drift exactly as hit-probability discrepancy times the normalized sensitivity, with no TV factor two |
| `abs_approximateTargetPolicyPoissonResidual_le_refreshSensitivity` | `Applications.ControlledQueueRefreshSensitivity` | Combines candidate-drift oscillation, sensitivity oscillation, and a hit-discrepancy budget `eta` into the residual `epsilon + sensitivityBound * eta`, with no extra `2 * (1 + B)` multiplier |
| `knownKernelSelectedCandidateDrift_finiteOscillation_le` | `Applications.ControlledQueueSharpStructuredOPE` | Certifies the exact rational upper bound `58989951 / 9007199254740992` for the nominal selected candidate drift directly from the candidate, target-policy, score, transition, and shifted depth-twelve potential tables, without the invariant law, stationary risk, or generated residual table |
| `knownKernelSelectedRefreshSensitivity_finiteOscillation_le` | `Applications.ControlledQueueSharpStructuredOPE` | Certifies the exact rational upper bound `831542406207231 / 3236962232172544` for the selected normalized refresh sensitivity |
| `sharpStructuredResidual` | `Applications.ControlledQueueSharpStructuredOPE` | Defines the pathwise sharp residual as the two checked oscillation bounds combined with the nominal candidate's scalar persistence budget |
| `exists_controlledQueueSharpStructuredOPE_event` | `Applications.ControlledQueueSharpStructuredOPE` | For any true refresh parameter and deterministic initial observation fixed beforehand, intersects the fixed selected-atom risk and persistence events and bounds the stationary target-policy risk on one adaptive-trajectory outer event of complement mass at most `1/20` at every `n >= 2` |
| `exists_controlledQueueSharpStructuredReceipt_event` | `Applications.ControlledQueueSharpStructuredOPE` | Freezes true `gamma = 149/200`, initial observation `(eco, state 0)`, horizon `200000`, nominal candidate, supplied shifted depth-twelve potential, and queue-threshold/nominal-model Dirac posterior for the stationary target-policy risk on an adaptive trajectory; it is an event theorem, not a trace or numerical receipt |
| `sharpStructuredReceiptBoundary_evaluation_of_histogram` | `Applications.ControlledQueueSharpStructuredReceiptCore` | For any path matching a supplied physical transition histogram at horizon `200000`, bounds the frozen sharp primary boundary by the exact count-derived affine-Bessel endpoint with risk log/psi bounds `9` and `1/480` and persistence log/psi bounds `7` and `1/8064`; it contains no future histogram or threshold result |
| `sharpStructuredRetrospectivePathSummary_of_suffixEdgeHistogram` | `Applications.ControlledQueueSharpStructuredRetrospectiveReceipt` | Derives the selected score moments and persistence-hit count `152266` from the existing aligned `199999`-transition suffix histogram |
| `sharpStructuredRetrospectiveUpper_eq_primary` | `Applications.ControlledQueueSharpStructuredRetrospectiveReceipt` | Checks the exact risk-plus-residual ledger against `45318758321311224310665458696783373002366549 / 659558894102351266671449077672292808728248320` using no true parameter, invariant law, or exact stationary risk |
| `sharpStructuredRetrospectiveBoundary_lt_sixtyNineThousandths` | `Applications.ControlledQueueSharpStructuredRetrospectiveReceipt` | Bounds the sharp structured pathwise endpoint by `0.068710707605557... < 0.069` from the aligned retrospective histogram |
| `exists_controlledQueueSharpStructuredRetrospective_event` | `Applications.ControlledQueueSharpStructuredRetrospectiveReceipt` | For every fixed admissible refresh parameter under the path law started at `(action = 1, state = 1)`, supplies an outer event of complement mass at most `1/20` on which any path with the aligned retrospective histogram receives the exact sharp endpoint; it is not a simultaneous-in-parameter event or a named-path membership theorem |
| `sharpStructuredRetrospectiveFailureEvent_mass_le` | `Applications.ControlledQueueSharpStructuredRetrospectiveReceipt` | For each fixed admissible refresh parameter under the path law started at `(action = 1, state = 1)`, bounds by `1/20` the outer mass of the paths on which the aligned frozen histogram occurs while the displayed risk conclusion fails; the failure set is not asserted measurable, and the statement is neither histogram-conditioned nor simultaneous-in-parameter coverage |

The fixed prospective slice uses risk tilt `1/16`, persistence tilt `1/64`, and separate
failure budgets `1/40`. It has no fresh prospective trace or histogram, no
named-path good-event membership theorem, and no checked numerical endpoint
below the protocol threshold `< 0.10`. Its local protocol has not been
publicly preregistered. The independent generator/verifier implementation and
pre-beacon gate are checked locally, but a corrected code-freeze commit still
must be immutably bound with the protocol before the future-beacon seed is read.
Its version-one binding contains no final OSF registration GUID; the completed
registration response supplies that GUID, the archived-file metadata target
must match it, and the metadata size and SHA-256 must match the exact binding
bytes.

The retrospective slice uses the already-existing trace histogram rather than
fresh prospective data. It is an unknown-parameter certificate only within the
well-specified one-dimensional refresh family. It does not test that family,
give histogram-conditioned `19/20` coverage, or establish that a named trace
lies in the theorem-produced event.

## Controlled-queue refresh-family invariant uniqueness

| Declaration | Module | Role |
|---|---|---|
| `refreshTargetPolicyKernel_dobrushin_le_gamma` | `Applications.ControlledQueueRefreshUniqueness` | Bounds the Dobrushin coefficient of every target-policy kernel in the refresh family by its persistence parameter; it does not claim equality |
| `refreshTargetPolicyKernel_existsUnique_invariantPMF` | `Applications.ControlledQueueRefreshUniqueness` | Uses the strict refresh-parameter bound to prove existence and uniqueness of an invariant PMF for every state-based target policy; it does not compute the PMF |
| `queueHypothesisStationary_unique_of_refresh` | `Applications.ControlledQueueOPECatalog` | Identifies the catalog's chosen invariant PMF as the unique invariant law for its generated refresh-family kernel; it does not compute a stationary-risk value |

## Controlled-queue twelve-atom OPE catalog

| Declaration | Module | Role |
|---|---|---|
| `queueHypothesisPrior_apply` | `Applications.ControlledQueueOPECatalog` | Identifies the uniform prior on the four generated target policies paired with the three fixed Brier predictors as mass `1/12` per atom |
| `queueTransitionPrior_apply` | `Applications.ControlledQueueOPECatalog` | Checks that the fresh uniform prior covers all `48 * 48 * 2 = 4608` augmented transition coordinates with mass `1/4608` each |
| `queueHypothesisStationary_isInvariant` | `Applications.ControlledQueueOPECatalog` | Supplies a canonical noncomputable invariant PMF for each true target-policy kernel on the finite physical state space; it proves neither uniqueness nor an explicit stationary-risk value |
| `queueHypothesis_nominal_isOscillationContraction` | `Applications.ControlledQueueOPECatalog` | Specializes the nominal candidate's checked contraction upper bound to `3/4` for every one of the twelve policy--predictor atoms |
| `exists_nominalControlledQueueEmpiricalFiniteDepthOPE_event` | `Applications.ControlledQueueOPECatalog` | Instantiates one `19/20` outer event for the fixed nominal candidate, all twelve posterior atoms, and any depth fixed before the event, under positive visit mass for every augmented source row; the residual is `(3/4)^m + 4 (1 + B_m) etaAug` |

The application theorem uses `D = 1`, importance cap `3/2`, separate risk and
transition budgets `1/40`, singleton risk and transition tilts `1/4`, and a
fresh uniform full-support prior on all `48 * 48 * 2 = 4608` augmented
transition coordinates. The latter is intentionally not the frozen trace
configuration's 48 source-row weights; that configuration's tilt grid also
contains the inadmissible endpoint `1`, and its five-predictor weights include
two history-dependent predictors rather than the twelve stationary atoms.
The true environment, initial observation, nominal candidate, depth, catalogs,
and priors are fixed before the event. The conclusion is simultaneous over
posterior PMFs and time, but it does not prove all-row visitation or event
membership for the frozen trace, select a candidate or depth from data, or
provide a numerical confidence endpoint. A separate deterministic module below
identifies the invariant law and stationary risk for one fixed catalog atom;
that calculation is not a statement about the frozen path or the event.

## Controlled-queue explicit invariant law and stationary risk

| Declaration | Module | Role |
|---|---|---|
| `queueThresholdStationaryMass_isPMF` | `Applications.ControlledQueueInvariantRisk` | Checks that the explicit 24-entry rational mass vector is nonnegative and sums to one |
| `queueThresholdStationaryLaw_apply_toReal` | `Applications.ControlledQueueInvariantRisk` | Identifies every real-valued mass of the constructed PMF with its exact rational table entry |
| `queueThresholdNominalTargetKernel_apply_toReal` | `Applications.ControlledQueueInvariantRisk` | Evaluates the nominal environment under target-policy index `1` as an exact 24-state rational kernel |
| `queueThresholdStationaryLaw_isInvariant` | `Applications.ControlledQueueInvariantRisk` | Proves the explicit PMF invariant for the nominal candidate and queue-threshold target policy |
| `queueThresholdStationaryLaw_eq_catalogStationary` | `Applications.ControlledQueueInvariantRisk` | Uses strict Dobrushin contraction to identify the explicit PMF with the canonical noncomputable invariant witness for the corresponding catalog atom |
| `queueThreshold_nominalModelOverload_rowRisk` | `Applications.ControlledQueueInvariantRisk` | Evaluates the exact one-step Brier row-risk vector for target-policy index `1` and fixed-predictor index `2` |
| `queueThreshold_nominalModelOverload_stationaryRisk` | `Applications.ControlledQueueInvariantRisk` | Proves that the explicit stationary Brier risk is exactly `4338268437 / 67816493056`, hence below `13/200` |
| `queueThreshold_nominalModelOverload_catalogStationaryRisk` | `Applications.ControlledQueueInvariantRisk` | Rewrites the same exact risk through the canonical invariant witness and score stored in the twelve-atom catalog |

This is a deterministic known-model calculation for one predeclared atom: the
nominal environment, queue-threshold target (index `1`), and nominal-model
overload predictor (index `2`). It neither imports the frozen trace nor proves
good-event membership, a confidence bound, unknown-kernel usefulness, or any
data-adaptive selection license.

## Controlled-queue known-kernel numerical receipt

| Declaration | Module | Role |
|---|---|---|
| `exists_controlledQueueKnownKernelReceiptOPE_event` | `Applications.ControlledQueueKnownKernelReceipt` | Specializes the twelve-atom approximate target-policy OPE theorem to the generated fixed initial observation `(action = 1, state = 1)`, singleton tilt `1/16`, and failure mass at most `1/40`; the event is simultaneous over posterior PMFs and times `n >= 2` |
| `knownKernelReceiptPathSummary_of_suffixEdgeHistogram` | `Applications.ControlledQueueKnownKernelReceipt` | Converts the exact aligned `24 x 2 x 24` suffix-edge-histogram premise into the selected score sum and squared-score sum, preventing the off-by-one ambiguity that those two scalar moments alone cannot detect |
| `knownKernelReceipt_selectedBoundary_add_residual_le_d9_of_suffixEdgeHistogram` | `Applications.ControlledQueueKnownKernelReceipt` | Evaluates the selected queue-threshold/nominal-model depth-twelve boundary plus its exact residual envelope below the generated rational `d9` receipt |
| `knownKernelReceipt_selectedRisk_lt_seven_hundredths` | `Applications.ControlledQueueKnownKernelReceipt` | Combines the aligned histogram calculation with the event inequality to prove the selected stationary risk is below `7/100` |

The selected atom has exact stationary risk
`4338268437 / 67816493056`, a twelve-way uniform prior, ratio cap `3/2`, and a
generated depth-twelve shifted potential. The generator and independent
verifier bind the raw trace bytes to the aligned suffix histogram, while Lean
checks histogram-to-score arithmetic and the statistical endpoint. The final
path theorem still takes both the histogram premise and the event inequality:
it does not prove that the named path belongs to the theorem-produced event,
does not identify the generated potential with the generic finite-depth
constructor, and is not an unknown-kernel certificate.

## Controlled-queue target-policy score certificates

| Declaration | Module | Role |
|---|---|---|
| `fixedBrierScore_eq_squaredError` | `Applications.ControlledQueueTargetPolicyScores` | Identifies each of the three fixed queue predictors with squared error against the generated binary overload outcome |
| `fixedBrierScore_mem_Icc` | `Applications.ControlledQueueTargetPolicyScores` | Proves every fixed-predictor Brier score lies in `[0,1]`; the two causal Beta predictors remain outside this stationary-score interface |
| `fixedBrierScore_centeredTargetPolicyRowRisk_finiteOscillation_le_one` | `Applications.ControlledQueueTargetPolicyScores` | Instantiates the generic envelope `D = 1` uniformly over all generated candidates, target policies, fixed predictors, and reference PMFs; it does not claim the sharper candidate-specific constants |
| `controlCostScore_mem_Icc` | `Applications.ControlledQueueTargetPolicyScores` | Proves the generated normalized control cost lies in `[0,1]` |
| `behavior_targetPolicy_overlap` | `Applications.ControlledQueueTargetPolicyScores` | Lifts exact uniform behavior mass `1/2` to pointwise history-interface overlap for all four generated target policies |
| `behavior_targetPolicy_ratioBound_three_halves` | `Applications.ControlledQueueTargetPolicyScores` | Lifts the generated target-policy mass bound `3/4` to the exact controlled importance-ratio cap `3/2` |

These score and policy results are deterministic model certificates, not a
confidence statement. They do not themselves construct invariant PMFs, import
the frozen trace, or establish membership of any path in a statistical good
event. They sit alongside the independent contraction layer below; a later
fixed-catalog instantiation can combine the two layers.

## Controlled-queue candidate contraction

| Declaration | Module | Role |
|---|---|---|
| `candidateKernelTable_eq_massTable` | `Applications.ControlledQueueTypedModel` | Identifies the complete exported generated candidate table with the three-dimensional table obtained from the compact typed refresh-mixture mass accessor |
| `candidateRefreshBase_le_candidateKernelTableMass` | `Applications.ControlledQueueTypedModel` | Derives from the generated refresh-mixture specification that every candidate-kernel cell contains the declared common uniform-refresh mass |
| `candidateTargetPolicyKernel_common_minorization` | `Applications.ControlledQueueContraction` | Lifts the environment-cell floor through an arbitrary state-Markov target policy to a common uniform minorization of every induced state-kernel row |
| `candidateTargetPolicyKernel_dobrushin_le_gamma` | `Applications.ControlledQueueContraction` | Bounds the induced target-policy kernel's finite Dobrushin coefficient by the generated candidate weight `5/8`, `3/4`, or `7/8` |
| `candidateTargetPolicyKernel_isOscillationContraction` | `Applications.ControlledQueueContraction` | Supplies the oscillation-contraction premise used by finite-depth target-policy OPE for every state-Markov target policy |

The result is an upper bound, not a claimed exact coefficient: policy mixing
can make the induced coefficient smaller. `uniformStateReference` is a valid
finite-depth Poisson reference but is not claimed invariant for an arbitrary
target policy. These deterministic certificates do not identify the true
environment, construct a true invariant PMF, or certify the frozen trace.

## Dynamic target-policy comparators

| Declaration | Module | Role |
|---|---|---|
| `controlledTargetConditionalMean_eq_encounteredRisk_div` | `StochasticDynamics.DynamicTargetPolicyComparator` | Identifies the normalized behavior-law predictable mean with target one-step conditional risk at the encountered prefix |
| `posteriorAverage_forwardPrefixMean_controlledTargetConditionalMean` | `StochasticDynamics.DynamicTargetPolicyComparator` | Converts the posterior predictable-mean prefix average to posterior encountered target risk |
| `exists_dynamicTargetPolicyComparator_event` | `StochasticDynamics.DynamicTargetPolicyComparator` | One outer event controls every `n >= 2`, posterior PMF, and finite declared tilt atom for a known homogeneous environment |
| `dynamicTargetPolicyComparator_selected_of_simultaneous` | `StochasticDynamics.DynamicTargetPolicyComparator` | Pointwise path/time/posterior-dependent posterior and tilt substitution into the simultaneous event |
| `prefixControlledObservedImportanceScore_condExp` | `StochasticDynamics.PrefixDynamicTargetPolicyComparator` | Exact conditional mean under a known prefix/time-dependent controlled environment |
| `exists_prefixDynamicTargetPolicyComparator_event` | `StochasticDynamics.PrefixDynamicTargetPolicyComparator` | Comparator event for history-dependent targets and a known full-prefix environment kernel |
| `prefixDynamicTargetPolicyComparator_selected_of_simultaneous` | `StochasticDynamics.PrefixDynamicTargetPolicyComparator` | Pointwise selector corollary for the prefix-environment event |

These results control target one-step conditional risks at behavior-realized
prefixes. They do not identify target occupancy or value, estimate the
environment or propensities, or construct a full-trajectory importance ratio.

## Finite-horizon target-path change of measure

| Declaration | Module | Role |
|---|---|---|
| `controlledFinitePrefixExpectation_eq_trajectoryIntegral` | `StochasticDynamics.TargetPathChangeOfMeasure` | Identifies the recursive finite-prefix expectation with the corresponding marginal integral under the actual infinite trajectory law |
| `controlledFinitePrefixExpectation_changeOfMeasure` | `StochasticDynamics.TargetPathChangeOfMeasure` | Proves the exact finite-prefix target-versus-behavior likelihood-ratio identity |
| `prefixControlledTargetTrajectory_integral_changeOfMeasure` | `StochasticDynamics.TargetPathChangeOfMeasure` | States the change of measure directly for the actual infinite target and behavior trajectory laws |
| `prefixControlledTargetTrajectory_cylinder_changeOfMeasure` | `StochasticDynamics.TargetPathChangeOfMeasure` | Gives the measurable finite-prefix cylinder probability identity |
| `controlledFiniteHorizonRisk_changeOfMeasure` | `StochasticDynamics.TargetPathChangeOfMeasure` | Rewrites a finite-horizon target payoff as a likelihood-weighted behavior payoff |
| `prefixControlledTargetTrajectoryStateOccupancy_changeOfMeasure` | `StochasticDynamics.TargetPathChangeOfMeasure` | Recovers target terminal-state occupancy from the weighted behavior path law |
| `controlledFinitePrefixLikelihoodRatio_le_pow` | `StochasticDynamics.TargetPathChangeOfMeasure` | Bounds the cumulative weight by `C ^ n` under a supplied one-step ratio cap |

These are exact finite-horizon identities for finite state and action spaces.
They do not provide an anytime-valid full-trajectory importance-sampling
boundary, learned propensities, unknown-environment inference, or a
continuous-space result.

## Trajectory forward empirical-Bernstein PAC-Bayes

| Declaration | Module | Role |
|---|---|---|
| `exists_trajectoryEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.TrajectoryEmpiricalBernsteinPACBayes` | Finite-hypothesis, finite-state full-prefix capstone with one outer event for every `n >= 2`, posterior PMF, and declared finite tilt atom |
| `trajectoryCountableEmpiricalBernsteinPACBayesExceptionalEvent_mass_le` | `StochasticDynamics.TrajectoryEmpiricalBernsteinPACBayesCountable` | Bounds the countable union of singleton full-prefix trajectory events by `delta`; this is confidence allocation, not a master-e-process claim |
| `exists_trajectoryCountableEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.TrajectoryEmpiricalBernsteinPACBayesCountable` | Finite-state full-prefix event simultaneous over every `n >= 2`, finite posterior PMF, and natural-number geometric tilt atom |
| `exists_trajectoryCountableEmpiricalBernsteinPACBayes_allTime_vanishing_event` | `StochasticDynamics.TrajectoryEmpiricalBernsteinPACBayesCountable` | Allows arbitrary path- and time-dependent finite posterior PMFs, uses the explicit every-sample-size selector, and proves the exact observed boundary tends to zero |
| `exists_continuousTrajectoryEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.ContinuousTrajectoryEmpiricalBernsteinPACBayes` | Finite-state full-prefix adapter for arbitrary measurable hypotheses and every eligible posterior measure, deriving process measurability from coordinatewise parameter measurability |
| `JointlyStronglyMeasurableParameterizedTrajectoryScore` | `StochasticDynamics.ContinuousMeasurableTrajectoryEmpiricalBernsteinPACBayes` | Joint hypothesis/prefix/next-state measurability contract used to derive both filtered and ambient parameterized-process interfaces |
| `stronglyMeasurable_continuousMeasurableTrajectoryLowerProcess_filtered` | `StochasticDynamics.ContinuousMeasurableTrajectoryEmpiricalBernsteinPACBayes` | Derives filtered product measurability of the parameterized forward lower process from one supplied joint hypothesis/prefix/next-state score contract |
| `exists_continuousMeasurableTrajectoryEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.ContinuousMeasurableTrajectoryEmpiricalBernsteinPACBayes` | Deterministic-start capstone for arbitrary measurable state and hypothesis spaces, simultaneous over all `n >= 2`, eligible posterior measures, and a finite positive normalized tilt prior with `0 < lambda_j < 1` |
| `trajectoryGrowingPrefixForwardBesselPACBayesBoundary_le_LILEnvelope` | `StochasticDynamics.TrajectoryForwardBesselPACBayesOracle` | Transfers the observable square-root LIL-order envelope to the finite-state prefix-dependent trajectory boundary |
| `trajectoryGrowingPrefixForwardBesselPACBayesBoundary_tendsto_zero` | `StochasticDynamics.TrajectoryForwardBesselPACBayesOracle` | Proves the exact selected trajectory width tends to zero along every path for arbitrary time-varying finite posterior PMFs |
| `exists_trajectoryGrowingPrefixForwardBesselPACBayesOracle_event` | `StochasticDynamics.TrajectoryForwardBesselPACBayesOracle` | Controls posterior-averaged monitored conditional loss by empirical prequential loss plus the exact selected boundary on one path- and time-uniform event |
| `continuousMeasurableTrajectoryGrowingPrefixBoundary_le_atom` | `StochasticDynamics.ContinuousMeasurableTrajectoryForwardBesselPACBayesOracle` | The exact continuous-posterior trajectory boundary is no larger than any declared atom in the reporting-time geometric prefix |
| `exists_continuousMeasurableTrajectoryGrowingPrefixForwardBesselPACBayesOracle_event` | `StochasticDynamics.ContinuousMeasurableTrajectoryForwardBesselPACBayesOracle` | Arbitrary measurable-state trajectory capstone with continuous path-selected posteriors, ordinary monitored conditional-risk semantics, an observable LIL-order envelope, and vanishing width under the stated pathwise KL rate |

The measurable growing-prefix oracle is not finite in either hypotheses or
states. Its ordinary risk is posterior-averaged conditional loss along the
monitored trajectory, not stationary, population, future, or deployment risk.
The selected atom minimizes only the declared reporting-time prefix, is not an
all-real optimizer or a selected e-process, and the exact real-valued argmin is
noncomputable. Vanishing width requires the displayed pathwise posterior-KL
rate rather than following automatically for arbitrary continuous posteriors.

The arbitrary-state capstone requires a supplied jointly measurable bounded
score and a deterministic start. Its event is posterior-uniform, but it does
not construct a measurable selector or selected process, provide a random
initial law. The basic `Real` checker uses
a two-atom transition law and proves positive conditional variance without
evaluating the boundary. The separate Gaussian/fair-Boolean receipt proves
posterior finite-set mass zero, `KL = 1/32`, and boundary
`<= 489/1024 < 1/2` at `n = 64`, `delta = 1/8`, and `lambda = 1/2`; both
oriented mass-`1/4` sign-flip branches contain theorem-produced good paths with
positive observed Bessel variance for every fixed hypothesis. The receipt fixes
its posterior and tilt and still uses a two-atom state law. It is not an
atomless-dynamics receipt, selected-process theorem, or matched boundary
comparison.

The example theorem `receiptInformative_goodPath_exists` extracts a good path
from each oriented mass-`1/4` sign-flip branch, and
`receiptInformative_bothBranches_exist` supplies both paths. These receipt
declarations live in
`examples/CheckContinuousMeasurableTrajectoryGaussianWitness.lean`, outside the
library theorem index.

## Finite Markov prequential risk

| Declaration | Module | Role |
|---|---|---|
| `pathSquaredLoss_condExp` | `StochasticDynamics.MarkovRisk` | Derives the next-step squared-loss conditional expectation from the finite transition PMF and its Ionescu--Tulcea path law |
| `markovRiskInnovation_condExp_eq_zero` | `StochasticDynamics.MarkovRisk` | Centers observed loss minus transition-row conditional risk under the generated filtration |
| `markovRiskInnovation_condSecondMoment_le_one` | `StochasticDynamics.MarkovRisk` | Conservative unit conditional-second-moment bound retained as a simple compatibility lemma |
| `markovRiskInnovation_condSecondMoment_le_one_fourth` | `StochasticDynamics.MarkovRisk` | Sharp universal `1/4` conditional-second-moment bound for the centered `[0,1]` one-step loss |
| `runningMean_markovRiskInnovation` | `StochasticDynamics.MarkovRisk` | Identifies the innovation mean with observed prequential risk minus average conditional risk |
| `markovPrequentialRiskExceptionalEvent_mass_le_delta` | `StochasticDynamics.MarkovRisk` | Gives one measurable all-time finite-grid exceptional event with probability at most `delta` |
| `averageConditionalRisk_lt_empiricalPrequentialRisk_add_boundary_of_not_mem` | `StochasticDynamics.MarkovRisk` | Bounds average conditional risk by observed prequential loss plus the declared sub-Gamma boundary outside that event |
| `runningMean_markovRiskShortfall` | `StochasticDynamics.MarkovPACBayes` | Reorients the Markov innovation as conditional risk minus observed loss, the sign required for an upper-risk certificate |
| `posteriorAverage_runningMean_markovRiskShortfall` | `StochasticDynamics.MarkovPACBayes` | Identifies the posterior-averaged shortfall with posterior conditional risk minus posterior empirical prequential risk |
| `markovRiskShortfall_incrementAdapted` | `StochasticDynamics.MarkovPACBayes` | Preserves increment adaptedness under the risk-shortfall sign change |
| `measurable_markovRiskShortfall` | `StochasticDynamics.MarkovPACBayes` | Establishes measurability of every catalog member's risk-shortfall increment |
| `integrable_markovRiskShortfall` | `StochasticDynamics.MarkovPACBayes` | Establishes integrability under the actual finite Markov path law |
| `abs_markovRiskShortfall_le_one` | `StochasticDynamics.MarkovPACBayes` | Supplies the uniform absolute bound for `[0,1]` squared losses |
| `markovRiskShortfall_condExp_eq_zero` | `StochasticDynamics.MarkovPACBayes` | Derives conditional centering of the risk shortfall from the Markov path-law identity |
| `markovRiskShortfall_condSecondMoment_le_one_fourth` | `StochasticDynamics.MarkovPACBayes` | Transfers the sharp universal `1/4` conditional-second-moment proxy to the risk shortfall |
| `markovPACBayesAnyPosteriorUpperFailure_subset_processFailure` | `StochasticDynamics.MarkovPACBayes` | Embeds the risk-facing posterior failure event into the generic time-uniform PAC-Bayes process failure event |
| `markovPACBayes_allPosteriors_bound` | `StochasticDynamics.MarkovPACBayes` | Controls the raw all-time, all-posterior Markov failure set in outer probability at fixed tilt |
| `markovPACBayesExceptionalEvent_measurable` | `StochasticDynamics.MarkovPACBayes` | Proves measurability of the hull used for the public confidence event |
| `markovPACBayesRawFailure_subset_exceptionalEvent` | `StochasticDynamics.MarkovPACBayes` | Shows that the measurable hull contains every raw posterior-existential violation |
| `markovPACBayesExceptionalEvent_mass_le_delta` | `StochasticDynamics.MarkovPACBayes` | Gives one measurable exceptional event of ordinary probability at most `delta` |
| `markovPosteriorAverageConditionalRisk_lt_of_not_mem` | `StochasticDynamics.MarkovPACBayes` | Outside the common event, controls every posterior and every positive time by empirical prequential risk plus KL and the sub-Gamma boundary |
| `subGammaCgf_oneFourth_one_div` | `StochasticDynamics.MarkovPACBayes` | Rewrites the `1/4`-variance sub-Gamma contribution as `lambda / (8 * (1 - lambda / 3))` |
| `markovPACBayes_prequentialRisk_certificate` | `StochasticDynamics.MarkovPACBayes` | Publication-facing finite-catalog theorem with a measurable common event, all-time and all-posterior validity, and explicit KL penalty |
| `markovPACBayesTiltMixtureAnyPosteriorUpperFailure` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Risk-facing event in which some declared tilt, posterior, and positive time violates its exact prior-weight boundary |
| `markovPACBayesTiltMixtureAnyPosteriorUpperFailure_subset_processFailure` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Embeds the Markov risk-facing event into the finite hypothesis--tilt master-process failure event |
| `markovPACBayes_tiltMixture_allPosteriors_bound` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Controls the raw all-time, all-posterior, finite-tilt Markov failure set in outer probability through one master e-process |
| `markovPACBayesTiltMixtureExceptionalEvent` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Measurable hull of the Markov posterior/time/tilt failure event |
| `markovPACBayesTiltMixtureExceptionalEvent_measurable` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Proves measurability of the shared finite-tilt Markov exceptional event |
| `markovPACBayesTiltMixtureRawFailure_subset_exceptionalEvent` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Shows that the measurable hull contains every raw posterior/tilt violation |
| `markovPACBayesTiltMixtureExceptionalEvent_mass_le_delta` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Gives one measurable exceptional event containing every all-time/all-posterior/all-tilt violation, with ordinary probability at most `delta` |
| `markovPosteriorAverageConditionalRisk_lt_tiltMixture_of_not_mem` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Outside the shared event, every declared tilt and posterior obeys the weighted Markov prequential-risk boundary |
| `markovPosteriorAverageConditionalRisk_lt_tiltMixture_selected_of_not_mem` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Pointwise post-path selection of one predeclared tilt atom on the common event; no measurable or adapted selector and no added optional-stopping result |
| `markovPACBayes_tiltMixture_prequentialRisk_certificate` | `StochasticDynamics.MarkovPACBayesTiltMixture` | Publication-facing measurable certificate simultaneous over all positive times, posteriors, and declared finite tilt atoms |
| `markovPathMeasureInitial` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Mixes the checked deterministic-start finite Markov path laws against a supplied finite-state initial PMF |
| `markovPathMeasureInitial.instIsProbabilityMeasure` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Registers the mixed random-initial path law as a probability measure |
| `markovPathMeasureInitial_pure` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Recovers the deterministic-start Markov path law from a point-mass initial PMF |
| `markovPathMeasureInitial_real_le_of_forall_start` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Transfers a common raw-set mass bound from every deterministic start to any supplied finite initial PMF without a union bound |
| `markovPACBayes_tiltMixture_allPosteriors_bound_initialLaw` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Controls the shared all-time, all-posterior, all-tilt raw failure set under the mixed random-initial path law |
| `markovPACBayesTiltMixtureInitialLawExceptionalEvent` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Measurable hull of the shared failure set under the supplied random-initial path law |
| `markovPACBayesTiltMixtureInitialLawExceptionalEvent_measurable` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Proves measurability of the random-initial-law exceptional event |
| `markovPACBayesTiltMixtureRawFailure_subset_initialLawExceptionalEvent` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Shows the raw posterior/time/tilt failure set lies inside the random-initial measurable hull |
| `markovPACBayesTiltMixtureInitialLawExceptionalEvent_mass_le_delta` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Bounds the measurable random-initial exceptional event by the unchanged confidence level `delta` |
| `markovPosteriorAverageConditionalRisk_lt_tiltMixture_initialLaw_of_not_mem` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Gives the weighted finite-tilt Markov prequential-risk bound outside the random-initial common event |
| `markovPosteriorAverageConditionalRisk_lt_tiltMixture_initialLaw_selected_of_not_mem` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Permits pointwise post-path selection of one predeclared tilt atom under the random-initial common event |
| `markovPACBayes_tiltMixture_prequentialRisk_certificate_initialLaw` | `StochasticDynamics.MarkovPACBayesTiltMixtureInitialLaw` | Publication-facing finite-state certificate for any supplied initial PMF, simultaneous over positive times, posteriors, and declared tilt atoms |

## Supplied-Poisson stationary Markov risk

| Declaration | Module | Role |
|---|---|---|
| `IsInvariantPMF` | `StochasticDynamics.StationaryPoissonPACBayes` | Predicate asserting that a supplied finite PMF is invariant for the supplied transition matrix |
| `stationaryMarkovRisk` | `StochasticDynamics.StationaryPoissonPACBayes` | Stationary average of the one-step transition-row risk under the supplied PMF |
| `approximatePoissonResidual` | `StochasticDynamics.StationaryPoissonPACBayes` | Pointwise residual in the supplied Poisson equation relative to stationary risk |
| `IsExactPoissonSolution` | `StochasticDynamics.StationaryPoissonPACBayes` | Exact supplied-Poisson predicate requiring the residual to vanish at every state |
| `poissonCorrectedTransitionScore_mem_Icc` | `StochasticDynamics.StationaryPoissonPACBayes` | Keeps the affine Poisson-corrected score in `[0,1]` under an explicit potential-span bound |
| `conditionalTrajectoryRisk_poissonCorrectedTrajectoryScore` | `StochasticDynamics.StationaryPoissonPACBayes` | Identifies corrected conditional risk with stationary risk plus the pointwise Poisson residual |
| `sum_poissonPotential_increment` | `StochasticDynamics.StationaryPoissonPACBayes` | Telescopes potential increments along any finite trajectory prefix |
| `trajectoryEmpiricalPrequentialRisk_poissonCorrected` | `StochasticDynamics.StationaryPoissonPACBayes` | Expresses corrected empirical risk through observed transition risk and the exact endpoint correction |
| `stationaryPoissonEmpiricalBernsteinPACBayesBoundary` | `StochasticDynamics.StationaryPoissonPACBayes` | Combines the corrected-score empirical-Bernstein width, endpoint correction, and signed residual average |
| `exists_stationaryPoissonEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.StationaryPoissonPACBayes` | One outer-mass event controls stationary posterior risk for every `n >= 2`, posterior PMF, and declared finite tilt atom |
| `exists_stationaryPoissonEmpiricalBernsteinPACBayes_envelope_event` | `StochasticDynamics.StationaryPoissonPACBayes` | Replaces the signed path residual and endpoint by supplied posterior residual envelopes and `B / n` |
| `exists_stationaryExactPoissonEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.StationaryPoissonPACBayes` | Exact-Poisson specialization with zero residual and the exact telescoping endpoint term |
| `exists_stationaryExactPoissonEmpiricalBernsteinPACBayes_span_event` | `StochasticDynamics.StationaryPoissonPACBayes` | Exact-Poisson stationary-risk certificate with only the simple `B / n` endpoint price |
| `finiteOscillation_add_const_mul_le` | `StochasticDynamics.StationaryPoissonContraction` | Bounds the oscillation of `f + coefficient * g` by `epsilon + L * eta` from oscillation bounds on `f` and `g` and `abs coefficient <= eta` |
| `finiteDepthPoisson_residual_identity` | `StochasticDynamics.StationaryPoissonContraction` | Identifies the truncated Neumann potential's exact Poisson residual with `T^m (g - R)` |
| `iteratedMarkovPotentialMean_oscillation_le` | `StochasticDynamics.StationaryPoissonContraction` | Iterates a supplied oscillation contraction to the geometric factor `alpha^t` |
| `finiteDepthPoissonPotential_span` | `StochasticDynamics.StationaryPoissonContraction` | Bounds the depth-`m` potential span by the finite geometric sum times the centered-risk oscillation envelope |
| `finiteDepthPoissonResidual_le` | `StochasticDynamics.StationaryPoissonContraction` | Uses invariance and oscillation contraction to bound the pointwise residual by `alpha^m D` |
| `finiteDepthPoissonSpanBound_closed` | `StochasticDynamics.StationaryPoissonContraction` | Rewrites the geometric span as `D * (1 - alpha^m) / (1 - alpha)` when `alpha < 1` |
| `exists_stationaryFiniteDepthPoissonEmpiricalBernsteinPACBayes_closed_event` | `StochasticDynamics.StationaryPoissonContraction` | Instantiates the stationary empirical-Bernstein event with the constructed depth-`m` potential, closed span, and geometric residual |
| `finitePMFTotalVariation` | `StochasticDynamics.StationaryPoissonDobrushin` | Finite-PMF total variation using the probabilists' `L1 / 2` convention |
| `finiteDobrushinCoefficient` | `StochasticDynamics.StationaryPoissonDobrushin` | Maximum pairwise total variation between rows of a known finite transition kernel |
| `abs_finitePMFExpectation_sub_le_totalVariation_mul_oscillation` | `StochasticDynamics.StationaryPoissonDobrushin` | Sharp finite-PMF expectation duality with no extra factor two under the `L1 / 2` convention |
| `finitePMFTotalVariation_le_of_common_minorization` | `StochasticDynamics.StationaryPoissonDobrushin` | Bounds TV by `alpha` when two finite PMFs share the subprobability mass `(1 - alpha)` times a common reference PMF |
| `finiteDobrushinCoefficient_le_of_common_minorization` | `StochasticDynamics.StationaryPoissonDobrushin` | Lifts a common row minorization to a finite-kernel Dobrushin upper bound |
| `finiteDobrushinCoefficient_isOscillationContraction` | `StochasticDynamics.StationaryPoissonDobrushin` | Derives oscillation contraction directly from the computed finite Dobrushin coefficient |
| `isOscillationContraction_of_finiteDobrushinCoefficient_le` | `StochasticDynamics.StationaryPoissonDobrushin` | Turns any certified Dobrushin upper bound into an oscillation-contraction factor |
| `exists_stationaryFiniteDepthDobrushinEmpiricalBernsteinPACBayes_unit_event` | `StochasticDynamics.StationaryPoissonDobrushin` | Unit-range finite-depth stationary-risk certificate with contraction computed from the kernel |
| `depthTiltPolynomial_log_cost` | `StochasticDynamics.StationaryPoissonDepthSelection` | Expands the nested depth and geometric-tilt allocation to the exact joint logarithmic price |
| `stationaryPoissonDepthSelectionBoundary_eq_explicit` | `StochasticDynamics.StationaryPoissonDepthSelection` | Displays the complete selected-depth width, including observed hybrid-Bessel, endpoint, and residual terms |
| `stationaryPoissonDepthSelectionExceptionalEvent_mass_le` | `StochasticDynamics.StationaryPoissonDepthSelection` | Allocates one outer event over every finite depth and the countable geometric tilt catalog |
| `exists_stationaryPoissonDepthSelection_selected_event` | `StochasticDynamics.StationaryPoissonDepthSelection` | Permits path- and time-dependent depth, tilt, and finite-posterior substitution on the common event |
| `stationaryPoissonFiniteDepthArgmin_le` | `StochasticDynamics.StationaryPoissonDepthSelection` | Certifies the finite post-path depth argmin against every depth in its declared range |
| `logarithmicDepthTiltLogRate_tendsto_zero` | `StochasticDynamics.StationaryPoissonDepthSelection` | Shows that the joint allocation price vanishes at the geometric tilt's effective sample-size scale |
| `stationaryPoissonDepthSelectionBoundary_logarithmic_tendsto_zero` | `StochasticDynamics.StationaryPoissonDepthSelection` | Proves the full exact boundary vanishes for logarithmic depth and arbitrary time-varying finite posteriors |
| `exists_stationaryPoissonDepthSelection_allTime_vanishing_event` | `StochasticDynamics.StationaryPoissonDepthSelection` | One outer event combines all-time stationary-risk validity with the vanishing selected boundary |
| `markovPoissonDrift` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Candidate-comparable Poisson drift before subtracting a stationary target |
| `abs_markovPoissonDrift_sub_candidate_le` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Transfers Poisson drift across a row-TV kernel perturbation at price `(1 + B) * eta` |
| `abs_stationaryPoissonResidual_le_candidateOscillation` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Bounds the true stationary residual by candidate-drift oscillation plus the doubled row-TV price |
| `neg_poissonResidualAverage_le_candidateMaxGapAverage` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Replaces uniform candidate oscillation by an observed max-minus-running-mean correction along the path |
| `exists_stationaryRobustCandidatePoissonEmpiricalBernsteinPACBayes_path_event` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Path-adaptive stationary-risk event for a fixed candidate kernel and supplied row-TV envelope |
| `exists_stationaryRobustCandidatePoissonEmpiricalBernsteinPACBayes_event` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Uniform candidate-oscillation stationary-risk event with explicit doubled misspecification price |
| `exists_stationaryRobustCandidateFiniteDepthDobrushinPACBayes_event` | `StochasticDynamics.StationaryPoissonRobustCandidate` | Constructs the candidate finite-depth potential and exposes geometric plus row-TV residual terms |
| `finitePMFTotalVariation_triangle` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Triangle inequality for probabilists' finite total variation |
| `finiteDobrushinCoefficient_le_candidate_add_two_mul_rowTV` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Bounds the true Dobrushin coefficient by the candidate coefficient plus twice the row-TV radius |
| `candidateDobrushin_add_two_mul_rowTV_isOscillationContraction` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Turns the candidate coefficient and row-TV radius into a valid true-kernel oscillation factor |
| `invariantPMF_unique_of_finiteDobrushinCoefficient_lt_one` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Proves at most one supplied invariant PMF when the true finite coefficient is below one |
| `invariantPMF_unique_of_candidate_rowTV` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Certifies uniqueness among supplied true-kernel invariant PMFs from the candidate perturbation bound |
| `stationaryPosteriorMarkovRisk_eq_of_candidate_rowTV` | `StochasticDynamics.StationaryPoissonRobustInvariant` | Makes posterior stationary risk independent of the supplied invariant witness under the strict certificate |

The base bridge accepts the invariant PMF, potential, span bound, and optional
residual envelope as inputs. The finite-depth modules construct the potential
and its span and residual bounds from known-kernel contraction data, and the
Dobrushin specialization computes that contraction from the finite kernel.
The robust modules transfer from a fixed candidate kernel under a supplied
deterministic row-TV envelope and prove uniqueness among supplied invariant
PMFs under a strict candidate certificate. The depth-selection module instead
confidence-allocates over every finite depth and a fixed countable geometric
tilt catalog for one known kernel. The invariant PMF remains supplied. This
section does not estimate an unknown kernel or row-TV radius, validate a
same-data Poisson catalog built from a selected candidate kernel, or establish
mixing times, irreducibility, invariant-law existence, a measurable confidence
event, continuous-state validity, or unrestricted real-tilt selection.

## Empirical transition confidence for unknown finite kernels

| Declaration | Module | Role |
|---|---|---|
| `TransitionCoordinate` | `StochasticDynamics.EmpiricalTransitionConfidence` | Finite source--destination coordinate together with the direct or complement side |
| `transitionVisitMass` | `StochasticDynamics.EmpiricalTransitionConfidence` | Observed source-state visit count over the first `n` transitions |
| `transitionEdgeMass` | `StochasticDynamics.EmpiricalTransitionConfidence` | Observed source--destination transition count over the first `n` transitions |
| `empiricalTransitionFrequency` | `StochasticDynamics.EmpiricalTransitionConfidence` | Visited-row empirical transition frequency |
| `transitionCoordinateBoundary` | `StochasticDynamics.EmpiricalTransitionConfidence` | Dirac-posterior empirical-Bernstein boundary for one direct or complement coordinate |
| `transitionCoordinateRadius` | `StochasticDynamics.EmpiricalTransitionConfidence` | Two-sided coordinate radius normalized by positive source visit mass |
| `empiricalCandidateRowTotalVariation` | `StochasticDynamics.EmpiricalTransitionConfidence` | Empirical row discrepancy between a candidate kernel and observed transition frequencies |
| `empiricalTransitionRowRadius` | `StochasticDynamics.EmpiricalTransitionConfidence` | Sum of simultaneous coordinate radii on the probabilists' TV scale |
| `empiricalCandidateKernelTVBudget` | `StochasticDynamics.EmpiricalTransitionConfidence` | Maximum candidate row discrepancy plus statistical radius across all source states |
| `exists_empiricalTransitionCoordinate_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | One outer-mass event gives two-sided predictable-versus-observed bands for every coordinate and time `n >= 2` |
| `exists_empiricalTransitionFrequency_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | Normalizes the common coordinate event on every row with positive visit mass |
| `exists_empiricalCandidateRowTotalVariation_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | Certifies a row-TV ball for every candidate kernel introduced after the common event |
| `exists_selectedEmpiricalCandidateRowTotalVariation_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | Explicit path- and time-selected candidate specialization with no additional selection cost |
| `exists_empiricalCandidateKernelTV_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | Gives one uniform candidate-kernel row-TV budget when every source row has been visited |
| `exists_selectedEmpiricalKernelContraction_event` | `StochasticDynamics.EmpiricalTransitionConfidence` | Combines a selected candidate's empirical row-TV budget with Dobrushin perturbation, true-kernel contraction, and uniqueness among supplied invariant PMFs |
| `countableTransitionCoordinateBoundary` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Direct or complement coordinate boundary for one natural-number geometric tilt atom |
| `countableTransitionCoordinateRadius` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Two-sided countable-catalog coordinate radius normalized by source visits |
| `countableEmpiricalTransitionRowRadius` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Countable-catalog row radius in total-variation scale |
| `countableEmpiricalCandidateKernelTVBudget` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Maximum candidate discrepancy plus countable-catalog row radius |
| `countableTransitionCoordinateBoundary_selected_tendsto_zero` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Explicit geometric-atom coordinate boundary tends to zero along every path |
| `countableTransitionCoordinateRadius_selected_tendsto_zero_of_visitFrequency` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Normalized coordinate radius vanishes under positive limiting source frequency |
| `countableEmpiricalTransitionRowRadius_selected_tendsto_zero_of_visitFrequency` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Complete row-TV statistical radius vanishes under the same visit-frequency condition |
| `countableEmpiricalCandidateKernelTVBudget_selected_tendsto_zero` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Kernel budget vanishes only with positive row frequencies and vanishing candidate discrepancies |
| `exists_countableEmpiricalTransitionCoordinate_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | One outer-mass event controls all times, coordinates, and natural-number tilt atoms |
| `exists_countableEmpiricalTransitionFrequency_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Gives every visited row a normalized countable-catalog frequency band |
| `exists_countableEmpiricalCandidateRowTotalVariation_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Certifies every candidate row on the same countable event |
| `exists_selectedCountableEmpiricalCandidateRowTotalVariation_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Substitutes a path- and time-selected candidate row without a new event |
| `exists_countableEmpiricalCandidateKernelTV_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Gives a kernel-wide candidate TV budget when every row is visited |
| `exists_selectedCountableEmpiricalCandidateKernelTV_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Substitutes a selected candidate kernel inside the common event |
| `exists_countableEmpiricalTransitionGeometric_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Selects the explicit sample-size geometric atom and retains coordinate-boundary convergence |
| `exists_selectedCountableEmpiricalCandidateKernelTVGeometric_event` | `StochasticDynamics.EmpiricalTransitionConfidenceCountable` | Combines selected kernel validity with conditional vanishing of its countable TV budget |

The normalized row statements require positive source visit mass, and the
uniform kernel statement requires every row to have been visited. Candidate
selection is valid for these row-TV and contraction conclusions because the
candidate is quantified after the common coordinate event. This does not
construct an invariant PMF, prove invariant-law existence, give a mixing time,
or validate a Poisson potential or stationary-risk score selected from the same
trajectory without separate uniformization or sample splitting. The event is
controlled by outer mass; no measurability theorem is claimed.

## Finite invariant laws

| Declaration | Module | Role |
|---|---|---|
| `finiteKernelPushLinear` | `StochasticDynamics.FiniteInvariantExistence` | Linear push-forward of real state weights through a finite Markov kernel |
| `finiteKernelPushSimplex` | `StochasticDynamics.FiniteInvariantExistence` | Kernel push-forward as a self-map of the finite real probability simplex |
| `finiteKernelOrbit` | `StochasticDynamics.FiniteInvariantExistence` | Iterates the simplex push-forward from a supplied starting distribution |
| `finiteKernelCesaroVector` | `StochasticDynamics.FiniteInvariantExistence` | Real coordinate vector of the Cesaro average of the finite-kernel orbit |
| `finiteKernelCesaro` | `StochasticDynamics.FiniteInvariantExistence` | Cesaro orbit average packaged in the finite probability simplex |
| `exists_finiteKernelPushSimplex_fixedPoint` | `StochasticDynamics.FiniteInvariantExistence` | Uses compactness and the vanishing Cesaro defect to construct a simplex fixed point |
| `exists_invariantPMF` | `StochasticDynamics.FiniteInvariantExistence` | Every kernel on a nonempty finite state space has an invariant PMF |
| `finiteInvariantPMF` | `StochasticDynamics.FiniteInvariantExistence` | Noncomputable chosen invariant PMF supplied by finite-state existence |
| `finiteInvariantPMF_isInvariant` | `StochasticDynamics.FiniteInvariantExistence` | Proves invariance of the chosen finite invariant PMF |
| `existsUnique_invariantPMF_of_finiteDobrushinCoefficient_lt_one` | `StochasticDynamics.FiniteInvariantUniqueness` | Upgrades finite-state existence to a unique invariant PMF under strict true-kernel Dobrushin contraction |
| `existsUnique_invariantPMF_of_candidate_rowTV` | `StochasticDynamics.FiniteInvariantUniqueness` | Upgrades existence to uniqueness under a strict candidate row-TV contraction certificate |

Existence is algebraic and finite-state; `finiteInvariantPMF` is chosen with
classical choice and is not an executable stationary solver. Existence alone
does not imply uniqueness, irreducibility, convergence from arbitrary initial
laws, a convergence rate, or a mixing time. The two `ExistsUnique` theorems
require the displayed strict contraction hypotheses.

## Same-trajectory empirical stationary catalog

| Declaration | Module | Role |
|---|---|---|
| `empiricalStationaryCatalogSpan` | `StochasticDynamics.EmpiricalStationaryCatalog` | Closed candidate-specific span bound at a declared finite Poisson depth |
| `empiricalStationaryCatalogPotential` | `StochasticDynamics.EmpiricalStationaryCatalog` | Candidate-specific finite-depth potential fixed by the declared catalog |
| `empiricalStationaryCatalogCorrectedScore` | `StochasticDynamics.EmpiricalStationaryCatalog` | Unit-normalized trajectory score for one declared candidate and depth |
| `empiricalStationaryCatalogBoundary` | `StochasticDynamics.EmpiricalStationaryCatalog` | Selected boundary combining hybrid-Bessel/KL, endpoint, candidate residual, and row-TV transfer terms |
| `empiricalStationaryCatalogBoundary_eq_explicit` | `StochasticDynamics.EmpiricalStationaryCatalog` | Displays the candidate--depth--geometric-tilt confidence allocation in the logarithmic term |
| `empiricalStationaryCatalogCorrectedScore_mem_Icc` | `StochasticDynamics.EmpiricalStationaryCatalog` | Keeps every declared candidate--depth corrected score in `[0,1]` |
| `empiricalStationaryCatalogDepthAtomExceptionalEvent` | `StochasticDynamics.EmpiricalStationaryCatalog` | Risk failure set for one declared candidate and finite depth |
| `empiricalStationaryCatalogCandidateExceptionalEvent` | `StochasticDynamics.EmpiricalStationaryCatalog` | Countable union of depth-atom failures for one candidate |
| `empiricalStationaryCatalogExceptionalEvent` | `StochasticDynamics.EmpiricalStationaryCatalog` | Finite union of candidate failures for the predeclared risk catalog |
| `empiricalStationaryCatalogDepthAtomExceptionalEvent_mass_le` | `StochasticDynamics.EmpiricalStationaryCatalog` | Charges one candidate--depth atom its declared share of risk-event outer mass |
| `empiricalStationaryCatalogCandidateExceptionalEvent_mass_le` | `StochasticDynamics.EmpiricalStationaryCatalog` | Sums the polynomial depth allocation for one candidate |
| `empiricalStationaryCatalogExceptionalEvent_mass_le` | `StochasticDynamics.EmpiricalStationaryCatalog` | Bounds the full predeclared catalog risk event by `deltaRisk` |
| `empiricalStationaryCatalog_allPosteriors_of_not_mem` | `StochasticDynamics.EmpiricalStationaryCatalog` | Gives every candidate, depth, risk tilt, time, and finite posterior its stationary-risk bound outside the common risk event |
| `exists_empiricalStationaryCatalog_event` | `StochasticDynamics.EmpiricalStationaryCatalog` | Intersects the risk catalog and same-path transition confidence at total cost `deltaRisk + deltaTransition` |
| `exists_selectedEmpiricalStationaryCatalog_event` | `StochasticDynamics.EmpiricalStationaryCatalog` | Permits path- and time-selected candidate, depth, both tilts, and posterior substitution on visited rows |
| `exists_selectedCanonicalEmpiricalStationaryCatalog_event` | `StochasticDynamics.EmpiricalStationaryCatalog` | Removes the supplied invariant premise by targeting the chosen finite invariant PMF |

The candidate kernels, reference PMFs, centered-risk envelopes, and score
catalog are fixed before the trajectory. Selection is valid only by
substitution among these declarations on the common event; an arbitrary
path-fitted candidate is not covered. The transition-normalized conclusion
requires every source row to have positive visit mass. The event is controlled
by outer mass and is not separately proved measurable, the selected boundary
is not asserted to be an e-process, and the result does not provide random
initial laws, continuous-state validity, irreducibility, or mixing guarantees.

## Named tail-probability corollaries

| Declaration | Module | Role |
|---|---|---|
| `chernoff_tail` | `Concentration.NamedTails` | Generic two-sided sub-Gaussian tail `P(abs X ≥ t) ≤ 2 exp(-t²/(2c))` from an MGF bound |
| `subGaussianMGF_tail_twoSided` | `Concentration.NamedTails` | Centered two-sided sub-Gaussian tail `P(abs (X - E X) ≥ t) ≤ 2 exp(-t²/(2c))` |
| `hoeffding_mean_tail_twoSided` | `Concentration.NamedTails` | Two-sided Hoeffding tail for the sample mean `P(abs (X̄ - E X̄) ≥ t) ≤ 2 exp(-2 n t²/(b-a)²)` |
| `bernstein_tail` | `Concentration.NamedTails` | Two-sided Bernstein tail `P(abs X ≥ ε) ≤ 2 exp(-ε²/(2(v + bε/3)))` for a finite distribution |
| `bennett_tail` | `Concentration.NamedTails` | Two-sided Bennett / sub-Gamma tail at a chosen `λ` for a finite distribution |

## Distribution bridges and sample statistics

| Declaration | Module | Role |
|---|---|---|
| `bernoulliPMF` | `Statistics.Bernoulli` | Bernoulli(p) probability mass function on `Bool` |
| `bernoulliMean_eq` | `Statistics.Bernoulli` | Bernoulli mean equals `p` |
| `bernoulliVariance_eq` | `Statistics.Bernoulli` | Bernoulli variance equals `p(1 - p)` |
| `bernoulli_bernstein_tail` | `Statistics.Bernoulli` | Two-sided Bernstein tail specialized to Bernoulli(p) |
| `sampleMean` | `Statistics.SampleStatistics` | Sample mean `(1/n) ∑ x i` of a finite sample |
| `sampleVariance` | `Statistics.SampleStatistics` | Population-form sample variance `(1/n) ∑ (x i - x̄)²` |
| `sampleVariance_nonneg` | `Statistics.SampleStatistics` | Sample variance is nonnegative |
| `sampleVariance_eq_secondMoment_sub_meanSq` | `Statistics.SampleStatistics` | Variance decomposition `Var = E[X²] - x̄²` |
| `sampleMean_hoeffding_tail` | `Statistics.SampleStatistics` | Two-sided Hoeffding tail for the named sample mean |

## Classical estimation

| Declaration | Module | Role |
|---|---|---|
| `weightedExpectation` | `Statistics.ClassicalEstimation` | Finite weighted expectation `∑ w x · X x`, the population-mean primitive |
| `weightedExpectation_linear` | `Statistics.ClassicalEstimation` | Linearity of the weighted expectation in the estimator |
| `sampleMean_unbiased_finite` | `Statistics.ClassicalEstimation` | Sample mean is unbiased for the finite population mean |
| `sampleVarianceBessel` | `Statistics.ClassicalEstimation` | Bessel-corrected sample variance `(1/(n-1)) ∑ (x i - x̄)²` |
| `sampleVarianceBessel_unbiased_finite` | `Statistics.ClassicalEstimation` | Bessel-corrected sample variance is unbiased for the finite-population variance |
| `bernoulliScoreAtSampleMean_eq_zero` | `Statistics.ClassicalEstimation` | Bernoulli log-likelihood score vanishes at the sample-mean MLE |
| `bernoulliLogLikelihood_global_argmax_from_count` | `Statistics.ClassicalEstimation` | Sample mean is the global Bernoulli log-likelihood maximizer |
| `gaussianKnownVarianceLogLikelihood_mle` | `Statistics.ClassicalEstimation` | Sample mean is the known-variance Gaussian MLE |
| `horvitzThompson_design_unbiased` | `Statistics.ClassicalEstimation` | Horvitz-Thompson estimator is design-unbiased for the finite-population total |
| `bootstrapMean_eq_sampleMean` | `Statistics.ClassicalEstimation` | Bootstrap-resample mean equals the sample mean |

## Fisher information and Cramér-Rao

| Declaration | Module | Role |
|---|---|---|
| `weightedVariance` | `Statistics.FisherInformation` | Finite weighted variance of an estimator under a weight vector |
| `weightedCovariance` | `Statistics.FisherInformation` | Finite weighted covariance of two functions |
| `scoreFunction` | `Statistics.FisherInformation` | Score `∂_θ log p(x; θ)` as `pmfDeriv / pmf` |
| `fisherInformation` | `Statistics.FisherInformation` | Fisher information as the weighted variance of the score |
| `score_mean_zero_of_finite_regular` | `Statistics.FisherInformation` | Score has zero mean under regularity (`∑ p' = 0`) |
| `covariance_score_eq_deriv_mean` | `Statistics.FisherInformation` | Estimator-score covariance equals the derivative of the estimator mean |
| `covariance_cauchy_schwarz` | `Statistics.FisherInformation` | Weighted Cauchy-Schwarz: `Cov² ≤ Var · Var` |
| `cramerRao_unbiased` | `Statistics.CramerRao` | Cramér-Rao lower bound `1 / I(θ) ≤ Var(T)` for an unbiased estimator |
| `bernoulliFisherInformation` | `Statistics.CramerRao` | Bernoulli Fisher information `1 / (p(1-p))` |
| `bernoulliHalfFisherInformation` | `Statistics.CramerRao` | Concrete witness: `I(1/2) = 4` |
| `bernoulliHalfCramerRaoWitness` | `Statistics.CramerRao` | Concrete witness: identity estimator attains variance `1/4 = 1 / I(1/2)` |

## Finite exponential families

| Declaration | Module | Role |
|---|---|---|
| `finitePartition` | `Statistics.ExponentialFamily` | Finite exponential-family partition sum `Z(theta)` |
| `finiteLogPartition` | `Statistics.ExponentialFamily` | Log-partition function `A(theta) = log Z(theta)` |
| `finiteExponentialPMF` | `Statistics.ExponentialFamily` | Natural-parameter finite exponential-family probability mass |
| `finiteExponentialPMFDeriv` | `Statistics.ExponentialFamily` | Natural-parameter derivative of the finite exponential-family mass |
| `finitePartition_pos` | `Statistics.ExponentialFamily` | Positive base weights give positive finite partition sum |
| `finiteExponentialPMF_sum_one` | `Statistics.ExponentialFamily` | Normalized exponential-family masses sum to one |
| `finiteExponentialPMF_pos` | `Statistics.ExponentialFamily` | Positive base weights give positive normalized masses |
| `finitePartition_hasDerivAt` | `Statistics.ExponentialFamily` | Termwise derivative of the finite partition sum |
| `finiteExponentialFamily_mean_eq_logPartition_deriv` | `Statistics.ExponentialFamily` | Finite exponential-family mean equals the log-partition derivative numerator divided by `Z(theta)` |
| `finiteLogPartition_hasDerivAt` | `Statistics.ExponentialFamily` | Log-partition derivative identity `A'(theta) = E_theta[T]` |
| `finiteLogPartition_hasDerivAt_of_positiveBase` | `Statistics.ExponentialFamily` | Positive-base wrapper for `A'(theta) = E_theta[T]` |
| `finiteExponentialPMF_hasDerivAt` | `Statistics.ExponentialFamily` | Derivative of the normalized finite exponential-family mass |
| `finiteMean_hasDerivAt` | `Statistics.ExponentialFamily` | Differentiating the finite mean gives a centered second moment |
| `finiteMean_deriv_eq_variance` | `Statistics.ExponentialFamily` | Centered second-moment derivative equals finite weighted variance |
| `finiteLogPartition_hasSecondDerivAt` | `Statistics.ExponentialFamily` | Log-partition curvature identity `A''(theta) = Var_theta(T)` |
| `finiteLogPartition_hasSecondDerivAt_of_positiveBase` | `Statistics.ExponentialFamily` | Positive-base wrapper for `A''(theta) = Var_theta(T)` |
| `finiteExponentialFamily_variance_eq_logPartition_secondDeriv` | `Statistics.ExponentialFamily` | Finite exponential-family variance equals log-partition second derivative |
| `finiteExponentialFamily_score_eq_centered` | `Statistics.ExponentialFamily` | Natural-parameter score equals the centered sufficient statistic |
| `finiteExponentialFamily_fisherInformation_eq_variance` | `Statistics.ExponentialFamily` | Natural-parameter Fisher information equals finite variance |
| `finiteExponentialFamily_logPartition_secondDeriv_eq_fisherInformation` | `Statistics.ExponentialFamily` | Direct bridge `I(theta) = A''(theta)` |
| `bernoulliNaturalBase` | `Statistics.ExponentialFamily` | Bernoulli natural-family base weights on `Bool` |
| `bernoulliNaturalStatistic` | `Statistics.ExponentialFamily` | Bernoulli natural sufficient statistic `1{true}` |
| `bernoulliNatural_partition` | `Statistics.ExponentialFamily` | Bernoulli natural partition sum is `1 + exp(theta)` |
| `bernoulliNatural_logPartition_zero` | `Statistics.ExponentialFamily` | Bernoulli natural log-partition at `theta = 0` is `log 2` |
| `bernoulliNatural_mean_zero` | `Statistics.ExponentialFamily` | Bernoulli natural mean at `theta = 0` is `1/2` |
| `bernoulliNatural_logPartition_deriv_zero` | `Statistics.ExponentialFamily` | Bernoulli natural `A'(0) = 1/2` |
| `bernoulliNatural_pmf_zero` | `Statistics.ExponentialFamily` | Both Bernoulli natural atoms have mass `1/2` at `theta = 0` |
| `bernoulliNatural_variance_zero` | `Statistics.ExponentialFamily` | Bernoulli natural variance at `theta = 0` is `1/4` |
| `bernoulliNatural_logPartition_secondDeriv_zero` | `Statistics.ExponentialFamily` | Bernoulli natural `A''(0) = 1/4` |
| `bernoulliNatural_fisher_zero` | `Statistics.ExponentialFamily` | Bernoulli natural Fisher information at `theta = 0` is `1/4` |
| `bernoulliNatural_fisher_eq_variance_zero` | `Statistics.ExponentialFamily` | Bernoulli natural Fisher information equals variance at `theta = 0` |
| `bernoulliNatural_witness` | `Statistics.ExponentialFamily` | Concrete Bernoulli witness with mean `1/2`, variance `1/4`, and Fisher information `1/4` |

## Glivenko-Cantelli

| Declaration | Module | Role |
|---|---|---|
| `lowerRayIndicator` | `GlivenkoCantelli` | Closed lower-ray indicator `1{x ≤ z}` as the empirical-CDF integrand |
| `strictLowerRayIndicator` | `GlivenkoCantelli` | Open lower-ray indicator `1{x < z}`, the atom-safe upper bracket |
| `empiricalCDF` | `GlivenkoCantelli` | Empirical CDF as the lower-ray indicator-class empirical average |
| `empiricalCDFUniformDeviation` | `GlivenkoCantelli` | Uniform empirical-CDF deviation `sup_x abs(F_n(x) - F(x))` |
| `IsGCClass` | `GlivenkoCantelli` | Glivenko-Cantelli class predicate: a.s. uniform-deviation convergence to zero |
| `lowerRayGC_iff_classicalGlivenkoCantelli` | `GlivenkoCantelli` | The classical empirical-CDF GC statement is exactly the lower-ray indicator-class GC statement |
| `empiricalCDF_eq_lowerRayEmpiricalAverage` | `GlivenkoCantelli` | Empirical CDF equals the lower-ray indicator empirical average |
| `integral_lowerRayIndicator_comp_eq_cdf` | `GlivenkoCantelli` | Population lower-ray mass equals the CDF of the pushed-forward law |
| `lowerRayBracketing_uniformDeviation_bound` | `GlivenkoCantelli` | Deterministic finite-grid bracketing bound on the uniform empirical-CDF deviation |
| `finiteLowerRayBracketingGrid` | `GlivenkoCantelli` | Finite grid of bracket points that controls every threshold at a chosen mesh |
| `lowerRayPointwiseStrongLaw` | `GlivenkoCantelli` | Pointwise empirical-CDF strong law at a fixed threshold from the mathlib strong law |
| `strictLowerRayPointwiseStrongLaw` | `GlivenkoCantelli` | Open-upper-bracket pointwise strong law, the atom-safe companion |
| `classicalGlivenkoCantelli_of_pointwise_lowerRay` | `GlivenkoCantelli` | Uniform a.s. GC from pointwise convergence on closed and strict lower rays |
| `classicalGlivenkoCantelli_iid` | `GlivenkoCantelli` | Classical Glivenko-Cantelli for i.i.d. real samples: empirical CDF converges uniformly a.s. to the population CDF |
| `vcHoeffdingBridge_for_gcClass` | `GlivenkoCantelli` | Wraps the GC class into the finite-class VC/Hoeffding empirical-process surface |
| `rademacherERMBridge_for_gcClass` | `GlivenkoCantelli` | Wraps the GC class into the Rademacher ERM generalization surface |
| `vcPacBayesHybridBridge_for_gcClass` | `GlivenkoCantelli` | Wraps the GC class into the VC/PAC-Bayes hybrid surface |
| `bernoulliThreeZerosOneOne_uniformDeviation_le_quarter` | `GlivenkoCantelli` | Concrete non-vacuity witness: explicit four-sample uniform empirical-CDF deviation `≤ 1/4` |

## Partial dependency view for the original finite-class spine

```mermaid
flowchart BT
    defs["Risk / ERM / GhostSample"]
    rad["Empirical Rademacher"]
    sym["Symmetrization"]
    azuma["Azuma tail"]
    massart["Massart"]
    vc["Sauer-Shelah + binary VC bridge"]
    erm["Effective-growth ERM excess-risk tail"]
    contraction["Finite contraction"]
    linear["Linear predictors"]
    finite_chain["Finite sub-Gaussian chaining"]
    finite_dudley["Finite Dudley entropy budgets"]
    stability["Finite iid stability adapter"]

    defs --> rad --> sym --> erm
    azuma --> erm
    massart --> erm
    vc --> erm
    rad --> contraction
    rad --> linear
    finite_chain --> finite_dudley
    defs --> stability
```

## Brier risk certificates for iid forecasts

The [CSV risk certificate](../applications/brier_monitor/iid-risk.md) applies
the empirical-Bernstein theorem to a forecast selected from a fixed catalog.
The [Lean module](../FormalSLT/Applications/IidBrierRiskCertificate.lean)
exports `anytime_event` for repeated inspection and `fixed_event` for the
Hoeffding comparison at one prespecified sample size.

For weighted probabilities, [ensemble risk](../FormalSLT/Applications/EnsembleBrierRisk.lean)
expands the squared loss into pairwise error products. The theorems
`anytime_blend_event` and `fixed_blend_event` cover all convex weights
simultaneously. For two models, `optimal_two` verifies a minimizer of the
resulting quadratic upper bound.
