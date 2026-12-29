/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Robby Sneiderman
-/

import FormalSLT.PACBayesKL
import FormalSLT.PACBayes.FinitePMFBridge
import FormalSLT.PACBayesFiniteProductMGF
import FormalSLT.PACBayesBoundedLoss
import FormalSLT.PACBayesMcAllester
import FormalSLT.PACBayesSeeger
import FormalSLT.PACBayesBernstein
import FormalSLT.PACBayes.McAllesterBound
import FormalSLT.PACBayes.McAllesterBoundGeneral
import FormalSLT.PACBayes.Compiler
import FormalSLT.PACBayes.Generated.Cert_A
import FormalSLT.PACBayes.Generated.Cert_B
import FormalSLT.PACBayes.Generated.Cert_C
import FormalSLT.PACBayes.Generated.Cert_D
import FormalSLT.PACBayes.Generated.Cert_E
import FormalSLT.PACBayes.VitaleLemma
import FormalSLT.PACBayes.GaussianKL
import FormalSLT.PACBayes.GaussianMeasureKL
import FormalSLT.PACBayes.StabilityBridge
import FormalSLT.PACBayes.VitaleAnalytic
import FormalSLT.PACBayes.BernsteinAnalytic
import FormalSLT.PACBayes.IndicatorVariance
import FormalSLT.PACBayes.FiniteProductBernstein
import FormalSLT.PACBayes.IndicatorBernsteinMoment
import FormalSLT.PACBayes.IndicatorBernsteinConfidence
import FormalSLT.PACBayes.IndicatorBernsteinLowRisk
import FormalSLT.PACBayes.IndicatorBernsteinTiltCatalog
import FormalSLT.PACBayes.FiniteEmpiricalVariance
import FormalSLT.PACBayes.FiniteEmpiricalVarianceReverse
import FormalSLT.PACBayes.FiniteEmpiricalVarianceReversePACBayes
import FormalSLT.PACBayes.FiniteEmpiricalVarianceMatching
import FormalSLT.PACBayes.FiniteEmpiricalVarianceMGF
import FormalSLT.PACBayes.FiniteEmpiricalVariancePACBayes
import FormalSLT.PACBayes.FiniteBoundedLossBernstein
import FormalSLT.PACBayes.FiniteEmpiricalBernsteinRisk
import FormalSLT.PACBayes.FiniteEmpiricalVarianceTiltCatalog
import FormalSLT.PACBayes.FiniteEmpiricalBernsteinRiskCatalog
import FormalSLT.PACBayes.FiniteExponentialTilt
import FormalSLT.PACBayes.FiniteExponentialTiltProduct
import FormalSLT.PACBayes.FiniteBoundedLossExponentialTilt
import FormalSLT.PACBayes.FiniteJointMeanVarianceMGF
import FormalSLT.PACBayes.FiniteJointMeanVariancePACBayes
import FormalSLT.PACBayes.FiniteJointMeanVarianceResidual
import FormalSLT.PACBayes.FiniteJointMeanVarianceReversePACBayes
import FormalSLT.PACBayes.ContinuousJointMeanVarianceReversePACBayes
import FormalSLT.PACBayes.ContinuousJointMeanVarianceReverseCatalog
import FormalSLT.PACBayes.FiniteJointMeanVarianceReverseCatalog
import FormalSLT.PACBayes.FiniteEmpiricalBernsteinSqrt
import FormalSLT.PACBayes.FiniteEmpiricalBernsteinReverseSqrt
import FormalSLT.PACBayes.ContinuousEmpiricalBernsteinReverseSqrt
import FormalSLT.PACBayes.InfiniteProductMeasureBridge
import FormalSLT.PACBayes.InfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.ContinuousInfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.GeneralObservationVarianceReverseEpoch
import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceMGF
import FormalSLT.PACBayes.GeneralObservationJointMeanVarianceReverseEpoch
import FormalSLT.PACBayes.GeneralObservationReversePACBayes
import FormalSLT.PACBayes.GeneralObservationEmpiricalBernsteinReverseSqrt
import FormalSLT.PACBayes.GeneralObservationInfiniteEmpiricalBernsteinStitch
import FormalSLT.PACBayes.GeneralObservationFiniteReduction
import FormalSLT.PACBayes.GeneralObservationFiniteHypothesis
import FormalSLT.PACBayes.FiniteTilt
import FormalSLT.PACBayes.PairLowerBound
import FormalSLT.PACBayes.GeneralObservationGibbsPosterior
import FormalSLT.PACBayes.GeneralObservationForwardEmpiricalBernstein
import FormalSLT.PACBayes.CountableJointMeanVariancePACBayes
import FormalSLT.PACBayes.CountableJointMeanVariancePosterior
import FormalSLT.PACBayes.ContinuousChangeOfMeasure
import FormalSLT.PACBayes.ContinuousPriorPosterior
import FormalSLT.PACBayes.BernsteinBound
import FormalSLT.PACBayes.McAllesterCompilerHighProbability
import FormalSLT.PACBayes.VCHybrid
import FormalSLT.PACBayes.ChangeOfMeasure
import FormalSLT.PACBayes.MaurerKL
import FormalSLT.PACBayes.TimeUniformPACBayes
import FormalSLT.PACBayes.TimeUniformScorePACBayes
import FormalSLT.PACBayes.ForwardPredictableTiltPACBayes
import FormalSLT.PACBayes.ForwardPredictableStrategyPACBayes
import FormalSLT.PACBayes.ForwardPredictableStrategyPACBayesCountable
import FormalSLT.PACBayes.TimeUniformTiltMixture
import FormalSLT.PACBayes.TimeUniformIID
import FormalSLT.PACBayes.ForwardBesselPACBayes
import FormalSLT.PACBayes.ForwardBesselPACBayesCountable
import FormalSLT.PACBayes.ForwardBesselPACBayesOracle
import FormalSLT.PACBayes.ForwardBesselPACBayesIID
import FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayes
import FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesCountable
import FormalSLT.PACBayes.ContinuousForwardPredictableMeanBesselPACBayesOracle
import FormalSLT.PACBayes.ContinuousSingularFractionBesselPACBayes
import FormalSLT.PACBayes.ContinuousTwoSidedSingularFractionBesselPACBayes
import FormalSLT.PACBayes.ContinuousTwoSidedSingularFractionExactOptimalPACBayes
import FormalSLT.PACBayes.ContinuousSleepingBettingPACBayes
import FormalSLT.PACBayes.ContinuousSleepingPredictableTiltPACBayes
import FormalSLT.PACBayes.ContinuousFiniteStrategySleepingPACBayes
import FormalSLT.PACBayes.ContinuousCountableSleepingEProcessPACBayes
import FormalSLT.PACBayes.FiniteModelCountableStrategyPACBayes
import FormalSLT.PACBayes.FiniteModelCountableSleepingEProcessPACBayes
import FormalSLT.PACBayes.TimeUniformIIDGrid
import FormalSLT.PACBayes.TimeUniformIIDTiltMixture
import FormalSLT.PACBayes.TimeUniformContinuousPACBayes
import FormalSLT.PACBayes.TimeUniformGaussianPACBayes
import FormalSLT.PACBayes.IIDContinuousGaussian
import FormalSLT.PACBayes.IIDContinuousGaussianGrid

/-!
# Stable PAC-Bayes imports

This declaration-free umbrella re-exports the supported finite, continuous,
Gaussian, finite-PMF/Mathlib KL interoperability, Bernstein,
empirical-variance concentration, fixed and finite-catalog
empirical-Bernstein risk, bounded-loss exponential-tilt variance comparison,
fixed-n joint mean/empirical-variance exponential moments, the one-event
joint mean/variance finite posterior catalog, exact residual envelope,
finite-horizon reverse Bessel and joint mean/variance PAC-Bayes epochs,
closed-form logarithmic-grid empirical-Bernstein bound, dyadically stitched
all-sample-size iid empirical-Bernstein events for finite and arbitrary
measurable hypothesis spaces, support-aware
countable master-mixture foundation and finite-posterior catalog-selector
layer, score e-process, finite weighted tilt e-process and its finite-IID
bounded-loss adapter, the finite-hypothesis/finite-declared-tilt
predictable-residual master e-process with a hybrid-Bessel lower-envelope
boundary for `n >= 2`, its countable-tilt arbitrary-measurable-hypothesis
extension and observable growing-prefix oracle, its IID bounded-loss
outer-mass wrapper, and
time-uniform PAC-Bayes surfaces. It also exports the finite-hypothesis
predictable time-varying tilt compiler: one event controls every time and
posterior while retaining the weighted linear and quadratic score terms, plus
its countable predeclared-strategy master process and finite-prefix selector.
The continuous-model surface also exports one two-axis master for a finite
strategy posterior and a countable sleeping-wake prior, with separate model
and strategy KL costs on a common time-uniform event.
The finite-model surface additionally exports one exact master for a
countable sleeping strategy catalog; on its common event, both the model
posterior and a posterior over the active strategy prefix may be selected
after observing the path, with separate KL charges.
For geometric empirical-Bernstein tilts, it additionally exports exact
post-data minimization over a growing prefix and an explicit observable
variance-adaptive, iterated-logarithm-order envelope.  The continuous-model
surface also exports a singular-fraction mixture whose one event controls
every eligible path-selected posterior and time with an observable one-sided
LIL-order conditional-prefix-mean bound, plus a two-sided corollary obtained by
intersecting the original and complemented one-sided events and splitting the
confidence budget equally between them.  The stronger two-sided event is
simultaneous over every admissible scalar fraction; a noncomputable corollary
then instantiates its attained scalar-fraction optimizer.  This exactness is
only over the scalar fraction, not over arbitrary predictable strategies.
-/
