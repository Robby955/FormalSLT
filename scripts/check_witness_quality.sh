#!/usr/bin/env bash
# Witness-quality gate: bans fake (check-only) non-vacuity witnesses.
#
# Why this exists: a `#check`/`#print axioms` file certifies well-typedness and
# axiom-cleanliness, but a `#check` CANNOT fail on a vacuous theorem, so it does
# not certify satisfiability (non-vacuity). For every headline theorem the paper
# cites as "witnessed", the example file must contain a CONCRETE instantiation
# (a `def`/`example`/`theorem`/`lemma`/`instance`/`abbrev`/`structure` that
# discharges the hypotheses on explicit data), not just `#check` lines.
#
# This gate scans the curated list of headline witness files (the concrete
# non-vacuity witnesses built for the 2026-06-23 soundness audit) and FAILS if
# any of them degenerates into a check-only file. It then runs a fixture pair:
# synthetic check-only, comment-only, and unrelated-trivial-declaration file
# MUST be detected as fake, while a linked concrete-witness file MUST pass.
#
# Run from CI alongside the example loop and the axiom gate.
set -euo pipefail

ROOT="$(git rev-parse --show-toplevel)"
cd "$ROOT"

# The parser blanks nested Lean comments and strings before inspecting commands.
# A CONCRETE file needs a top-level theorem/lemma/example/def that applies an
# independently audited target or a distinctive imported project declaration.
# This rejects keyword hits in prose and unrelated arithmetic declarations.
CHECKER="$ROOT/scripts/witness_quality_check.py"
if [ ! -f "$CHECKER" ]; then
  echo "FAIL: $CHECKER not found" >&2
  exit 1
fi

# Prints CONCRETE / FAKE / NONE / MISSING as its final line.
classify_witness() {
  local f="$1"
  if [ ! -f "$f" ]; then
    echo "MISSING"
    return 0
  fi
  python3 "$CHECKER" "$f" 2>/dev/null | tail -n 1 || true
}

# Curated headline witnesses: every theorem the paper cites as witnessed must
# point at a file here, and each file MUST be a concrete instantiation. Adding a
# new headline => add its witness file here.
# Each entry: theorem the file witnesses (see comment) -> the witness file.
#   atTop_time_uniform_confidence_sequence_subGamma
#   mixture_confidence_sequence_uniformPrior
#   flagshipFourComponent_conclusion_from_incrementModel
#   flagshipFiveComponent_conclusion_from_incrementModel
#   flagshipAnytimeValid_conclusion_from_incrementModel
#   pacbayes_mcallester_sqrt
#   finiteMcAllesterBoundedComplexity_badEventMass_le_delta
#   finitePACBayesBernsteinMargin_badEventMass_le_delta
#   indicator_finitePACBayesBernstein_fixedLambda_badEventMass_le_delta
#   indicator_posteriorRisk_le_twoThirds_of_not_mem
#   indicator_finitePACBayesBernstein_weightedCatalog_badEventMass_le_delta /
#     indicator_posteriorRisk_le_weightedLowRiskCatalog_selected_of_not_mem
#   finiteEmpiricalVariance_eq_pairwise /
#     finiteEmpiricalVariance_unbiased_finiteProduct (nonbinary Fin 3 loss at
#     levels 0, 1/2, 1; exact product-law expectation over all 27 samples)
#   bennett_mgf_le_one_add
#     (fair two-point law, nonconstant centered observable, positive retained
#     correction, and strict improvement over the exponential relaxation)
#   finiteEmpiricalVariance_lowerTailMGF_tolstikhinSeldin
#     (fair two-point law, nonconstant indicator loss, n = 2, eta = 1)
#   finiteEmpiricalVariancePACBayes_badEventMass_le_delta /
#     posteriorPopulationVariance_le_empiricalVariance_of_not_mem (unequal
#     Bool law, two distinct loss variances, genuinely sample-selected
#     posterior, two positive-mass good samples, certificate below 1/4)
#   finiteEmpiricalVariance_weightedCatalog_badEventMass_le_delta /
#     posteriorPopulationVariance_le_empiricalVariance_weightedCatalog_selected_of_not_mem
#     (unequal positive weights and distinct tilts, two posterior-dependent
#     selector branches, explicit positive-mass samples, and checked bounds
#     below 1/4)
#   posteriorRisk_le_empiricalRisk_add_empiricalVariance_of_not_mem (fair Bool
#     law, nonconstant loss, separate variance/risk budgets, combined bad mass
#     below one, and an existential good-sample final-risk witness)
#   finiteEmpiricalBernsteinRisk_weightedCatalog_badEventMass_le /
#     posteriorRisk_le_empiricalRisk_add_empiricalVariance_weightedCatalog_selected_of_not_mem
#     (two eta entries, two lambda entries, positive half-weights, separate
#     budgets, and genuinely sample-dependent variance/risk selectors)
#   finiteEmpiricalBernsteinSqrt_posteriorRisk_le_of_not_mem
#     (95% confidence, point-posterior KL = log 2, Bessel variance 16/63,
#     explicit good sample, and final theorem-produced ceiling below one)
#   exists_infiniteEmpiricalBernstein_event
#     (fair-Boolean infinite IID law, one event for every n >= 2, and a point
#     posterior selected from the first path coordinate; this is the structural
#     all-sample-size receipt, while numerical nonvacuity is supplied by the
#     separate balanced-64 fixed-sample witness)
#   exists_continuousInfiniteEmpiricalBernstein_event /
#     gaussianPosterior_nonVacuous_receipt
#     (Theta = (Fin 1 -> Real) x Bool, N(0,1) product fair-Boolean prior,
#      fixed N(1/4,1) product fair-Boolean posterior, posterior finite-set mass
#      zero, KL = 1/32, genuine unscaled zero-one sign-flip mismatch loss,
#      every nonempty-sample posterior empirical risk = 1/2, n = 2^20,
#      delta = 1/2, correction below 1/2, and theorem-produced RHS below 1;
#      gaussianPosterior_goodPath_exists gives a path outside the event;
#      no data-dependent continuous-posterior selection claim)
#   exists_generalInfiniteEmpiricalBernstein_event /
#     realObservation_nonVacuous_receipt
#     (any probability measure on the unit interval, the same Gaussian product
#      fair-Boolean prior and posterior, KL = 1/32, squared loss
#      (prediction - z)^2 attaining both endpoints, every nonempty-sample
#      posterior empirical risk <= 1/2, n = 2^20, delta = 1/2, correction
#      below 1/2, and theorem-produced RHS below 1;
#      realObservation_goodPath_exists gives a path outside the event;
#      no data-dependent posterior selection claim)
#   exists_uniformSelectedHypothesisEmpiricalBernstein_event /
#     twoModel_endpoint_premises_met
#     (two models scored in the unit interval, uniform prior, selected model
#      pays log 2, n = 4096, delta = 1/20; under the point law at the score
#      pair (1/20, 9/10) the repeating path lies off the event, the first
#      model has observed mean 1/20 and Bessel variance 0, and the
#      theorem-produced bound on its mean score is below 97/1000)
#   exists_gibbsPosteriorEmpiricalBernstein_event_of_nonneg /
#     gibbs_receipt_at_4096
#     (uniform prior over constant predictors in the unit interval, squared
#      loss, Gibbs posterior at lam = 64, n = 4096, delta = 1/20; under the
#      point law at 1/2 the repeating path lies off the event and the
#      theorem-produced bound on the Gibbs risk is below 7/20)
#   exists_generalForwardFixedTiltEmpiricalBernstein_event_closedForm /
#     forward_receipt_at_4096
#     (uniform prior over constant predictors in the unit interval, squared
#      loss, Gibbs posterior at temperature 64, tilt 1/2, n = 4096,
#      delta = 1/20; under the point law at 1/2 the repeating path lies off
#      the event and the theorem-produced bound on the risk is below 29/100)
#   exists_generalForwardSelectedTiltEmpiricalBernstein_event /
#     selected_receipt_at_4096
#     (the same instance with the tilt selected from the geometric catalog;
#      the theorem-produced bound on the risk is below 3/10)
#   vcPacBayesBernsteinPosteriorRisk_bound
#   empiricalBernstein_confidence_sequence_uniformPrior
#   FormalSLT.Concentration.NamedTails.bernstein_tail (two-sided, Rademacher witness)
#   maurer_pacbayes_kl_bound
#   eProcess_typeI_control / eProcess_product_of_supermartingale / eProcess_optionalContinuation
#   diagonalSpike_scalarCorrection_safe_iff_card_le /
#     diagonalSpike_logCorrection_ge_logCard
#     (fair-Boolean full-support law, exact coordinate expectation one,
#      uncorrected selected expectation two, weighted selected expectation one,
#      and exact raw/log correction necessity on the diagonal witness)
#   optimized_lambda_confidence_sequence_subGamma / subGammaLogLogWidth_loglog_rate
#   betting_confidence_sequence_of_condMean (concrete Rademacher witness, bet 1/4)
#   timeUniformPACBayes_bound (process-level Ville crossing, concrete Rademacher witness)
#   timeUniformPACBayes_tiltMixture_allPosteriors_bound
#     (one finite weighted hypothesis--tilt e-process, two distinct tilts,
#      a nonconstant Rademacher path, and one all-posterior Ville event)
#   timeUniformIIDPACBayes_tiltMixture_measurableExceptionalEvent_spec /
#     selected_of_not_mem_measurableExceptionalEvent
#     (finite IID/full-support two-tilt catalog, path-selected posterior and
#     atom, evaluated boundary at most 3/8, and an existential good path with
#     selected risk below 7/8; explicit selector-branch exercises are not
#     proved to lie on the good set)
#   timeUniformIIDGaussianPACBayes_bound (fair-Bernoulli product stream with
#     explicit KL, evaluated penalty, and a positive-mass failure cylinder)
#   timeUniformIIDGaussianPACBayes_grid_bound / selected_bound (two fixed
#     Gaussian posterior/tilt entries and an arbitrary sample-dependent selector)
#   cramerRao_unbiased / Bernoulli p = 1/2 Fisher-information witness
#   finiteLogPartition_hasDerivAt / finiteExponentialFamily_fisherInformation_eq_variance
#     (Bernoulli natural-parameter witness at theta = 0)
#   markovPrequentialRiskExceptionalEvent_mass_le_delta
#     (persistent two-state trajectory with an evaluated boundary radius
#      below 1/20 at n = 1024, delta = 1/20, lambda = 1/8)
#   markovPACBayes_prequentialRisk_certificate
#     (asymmetric two-state catalog with a path-selected point posterior)
#   markovPACBayes_tiltMixture_prequentialRisk_certificate
#     (asymmetric finite-state chain with fixed predictors, a full-support
#      two-tilt prior, a path-selected posterior and post-path tilt atom, both
#      selected boundaries below 1/20, and risk below 11/20; the two explicit
#      selector-branch paths are not proved good or positive-probability)
#   markovPACBayes_tiltMixture_prequentialRisk_certificate_initialLaw
#     (non-Dirac initial masses 1/3 and 2/3 on the same asymmetric chain,
#      exceptional mass at most 1/20, measurable good-complement mass at least
#      19/20, and the same selected posterior/tilt risk certificate)
#   trajectoryPACBayes_tiltMixture_prequentialRisk_certificate
#     (prefix-dependent Bool kernel and score with full-support rows; at time
#      two, two prefixes share the fixed initial and current states but differ
#      at the interior state, producing distinct kernel rows and score values;
#      the exact length-three cylinder masses are not evaluated)
#   exists_stationaryExactPoissonEmpiricalBernsteinPACBayes_span_event
#     (asymmetric Boolean Markov chain, supplied invariant PMF `(2/3,1/3)`,
#      two nonconstant exact Poisson potentials, corrected-score endpoints
#      `0` and `1`, and an all-time/all-posterior certificate at delta `1/20`)
#   exists_stationaryFiniteDepthDobrushinEmpiricalBernsteinPACBayes_closed_event
#     (asymmetric Boolean kernel with computed Dobrushin coefficient `1/4`,
#      attained oscillation contraction, exact depth-two potential and residual
#      values, and a finite-depth stationary certificate at delta `1/20`)
#   exists_dynamicTargetPolicyComparator_event /
#     exists_prefixDynamicTargetPolicyComparator_event
#     (history-dependent Boolean behavior and two target policies, reachable
#      same-current/different-interior histories, encountered risks `5/8` and
#      `3/8`, a prefix-dependent environment witness, full-support continuation
#      laws, and positive observed Bessel variation for both target atoms)
#   exists_stationaryTargetPolicyOPE_event
#     (finite Boolean states/actions with explicit behavior and target policies,
#      invariant target law, exact bounded Poisson potential, nonconstant
#      importance ratios, exact predictable mean, and positive Bessel variation)
#   prefixControlledTargetTrajectory_integral_changeOfMeasure
#     (fair Boolean behavior, target action mass `3/4`, deterministic
#      copy-action environment, exact one-step likelihood ratios `3/2` and
#      `1/2`, unit behavior expectation, and target occupancy `3/4` recovered
#      from the likelihood-weighted behavior path law)
#   informative_nonvacuous_receipt /
#     informative_allTime_vanishing_capstone
#     (genuinely prefix-dependent finite dynamics, static and online rules,
#      positive-mass supported branches that each contain a theorem-produced
#      good path for the corresponding data-selected point posterior,
#      KL = log 2, delta = 1/160, Bessel variance 1/512, exact countable-atom
#      costs at n = 512 and 2048, checked boundary enclosures 0.2738--0.2744
#      and 0.1432--0.1434, and strict same-path shrinkage; the catalog is fixed
#      before data and the countable endpoint is not a master selected e-process)
#   exists_stationaryPoissonDepthSelection_allTime_vanishing_event
#     (asymmetric two-state stationary chain, alpha = D = 1/4, nonconstant
#      finite-depth potentials, two exact depth boundaries on one prefix, a
#      finite argmin comparison, and exact logarithmic-depth width tending to
#      zero)
#   countableJointMeanVariance_catalogBadSamples_mass_le_delta /
#     countableJointMeanVariance_priorMoment_le_of_not_mem
#     (predeclared Nat-indexed geometric joint-pair catalog, one existential good
#     sample controlling every entry, explicit first-two confidence shares, and
#     an exercised null guard; the posterior-selector receipt is structural,
#     not a numerical nonvacuity witness)
#   exists_forwardIIDBesselPACBayes_event /
#     fairBoolForwardBessel_selected_goodPath_exists
#     (fair-Bool IID stream, two constant hypotheses, two positive declared
#     tilts, point-posterior KL = log 2, and path/time/posterior-dependent
#     selection; an outer-mass bound below one yields one good path carrying
#     every n >= 2 bound; the hybrid-Bessel width remains symbolic)
#   informative_nonvacuous_receipt
#     (biased-Bool IID stream, path-selected ERM posterior, unequal positive
#     tilt weights, KL = log 2, Bessel variance = 1/32, and a positive-mass
#     prefix cylinder that must contain a common-event good path; on that path
#     the theorem-produced risk ceiling is below 343/1000 and the checked
#     forward-Bessel boundary is strictly below the fixed-proxy sub-Gamma
#     boundary evaluated on the same prefix)
#   exists_stationaryRobustCandidateFiniteDepthDobrushinPACBayes_event
#     (true identity Bool kernel versus a fixed fair-row candidate, exact
#     row-TV distance 1/2, and a sharp obstruction showing that the doubled
#     misspecification price is necessary rather than a proof artifact)
#   exists_selectedEmpiricalKernelContraction_event /
#     transitionBalanced_candidate_contraction_threshold
#     (one all-time event for every transition coordinate and post-data
#     candidate; separately, a balanced Boolean prefix at n = 1024 has every
#     row visited 512 times, zero fair-candidate empirical discrepancy, kernel
#     TV budget below 1/4, and strict candidate perturbation contraction. The
#     arithmetic witness is conditional on good-event membership and does not
#     prove that the named path is good or a positive-probability intersection.)
#   exists_selectedEmpiricalStationaryCatalog_event
#     (two predeclared Boolean candidate kernels, exact depth-two span/residual
#     pairs, separate risk/transition budgets summing to 1/2, and two covered
#     paths exercising both selector branches without claiming either is good)
#   empiricalStationaryCatalog_allPosteriors_of_not_mem /
#     receiptInformative_bothBranches_exist
#     (fair true kernel, two predeclared candidate perturbations, branch mass
#      exactly 1/4 versus one common risk-event budget 1/8, theorem-produced
#      good paths in both data-selected candidate branches, point-posterior
#      KL = log 2, strictly positive observed Bessel variance, selected boundary
#      below 11/40, and final empirical-risk-plus-boundary below 7/8; row-TV
#      errors are supplied exactly and the reported depth is fixed at zero)
#   exists_continuousMeasurableTrajectoryEmpiricalBernsteinPACBayes_event /
#     receiptInformative_bothBranches_exist
#     (Real state space and `(Fin 1 -> Real) x Bool` hypothesis space;
#      shifted-Gaussian product posterior with finite-set mass zero and exact
#      KL 1/32; genuine zero-one sign-flip score; two opposite-sign cylinders
#      of mass 1/4 each intersect one common event of failure outer mass at
#      most 1/8; every fixed hypothesis has positive observed Bessel variance;
#      posterior empirical risk is 1/2 and the complete RHS is below one;
#      fixed posterior and tilt, and the state law itself has two-point support)
#   empirical-Bernstein / forward-Bessel exact arithmetic interface
#     (heterogeneous rational witnesses for prefix indexing, Bessel sums, both
#     hybrid branches, the `n = 2` and zero-variance edges, distinct cumulants,
#     boundary assembly, and catalog-weight multiplication; this is a
#     cross-language formula pin, not a stochastic non-vacuity receipt)
#   exists_balancedPath_conditional_numeric_certificate
#     (twenty-state frozen arithmetic path with exactly 200,000 transitions;
#      every row has 10,000 visits; exact oracle empirical risk 3/20; known-
#      kernel RHS below 1607/10000 and empirical-kernel RHS below 6407/10000;
#      transferred Dobrushin coefficient below one.  The concrete receipt does
#      not claim that the named path belongs to the theorem-produced event.)
#   supportedAtomBoundary_lt_trackedUpper /
#     conditionalRisk_lt_ninetyOneThousandths_of_goodEventInequality
#     (synthetic Brier arithmetic reconstructed from declared forecasts and
#      outcomes; the final risk endpoint remains conditional on the theorem's
#      good-event inequality and does not assert named-path membership)
HEADLINE_WITNESSES=(
  "examples/WitnessAtTopCS.lean"
  "examples/CheckAnytimeValidNonVacuityWitness.lean"
  "examples/CheckOptimizedLambdaCS.lean"
  "examples/AdversarialWitnessFlagshipFourComponent.lean"
  "examples/RefuteFlagshipFiveWitness.lean"
  "examples/CheckFlagshipAnytimeValidWitness.lean"
  "examples/CheckPACBayesMcAllesterSqrtWitness.lean"
  "examples/WitnessMcAllesterBadEventNonempty.lean"
  "examples/AdversarialWitnessBernstein.lean"
  "examples/CheckIIDIndicatorPACBayesBernstein.lean"
  "examples/CheckIndicatorBernsteinLowRisk.lean"
  "examples/CheckIndicatorBernsteinTiltCatalog.lean"
  "examples/CheckFiniteEmpiricalVariance.lean"
  "examples/CheckBernsteinMGF.lean"
  "examples/CheckFiniteEmpiricalVarianceMGF.lean"
  "examples/CheckFiniteEmpiricalVariancePACBayes.lean"
  "examples/CheckFiniteEmpiricalVarianceTiltCatalog.lean"
  "examples/CheckFiniteEmpiricalBernsteinRisk.lean"
  "examples/CheckFiniteEmpiricalBernsteinRiskCatalog.lean"
  "examples/CheckFiniteEmpiricalBernsteinSqrt.lean"
  "examples/CheckInfiniteEmpiricalBernsteinStitch.lean"
  "examples/CheckContinuousInfiniteEmpiricalBernsteinGaussianWitness.lean"
  "examples/CheckGeneralObservationInfiniteEmpiricalBernsteinWitness.lean"
  "examples/CheckGeneralObservationFiniteHypothesis.lean"
  "examples/CheckGeneralObservationGibbsPosterior.lean"
  "examples/CheckGeneralObservationForwardEmpiricalBernstein.lean"
  "examples/CheckFiniteJointMeanVariancePACBayes.lean"
  "examples/CheckFiniteJointMeanVarianceResidual.lean"
  "examples/CheckCountableJointMeanVariancePACBayes.lean"
  "examples/CheckVCHybridWitness.lean"
  "examples/CheckEmpiricalBernsteinNonVacuityWitness.lean"
  "examples/CheckNamedTails.lean"
  "examples/CheckMaurerKLNonVacuityWitness.lean"
  "examples/CheckEProcess.lean"
  "examples/CheckSelectionCost.lean"
  "examples/CheckAllocationLogLog.lean"
  "examples/CheckUniversalBoundaryLowerBound.lean"
  "examples/CheckBettingCSNonVacuityWitness.lean"
  "examples/CheckTimeUniformPACBayes.lean"
  "examples/CheckTimeUniformScorePACBayes.lean"
  "examples/CheckTimeUniformTiltMixture.lean"
  "examples/CheckTimeUniformIIDTiltMixture.lean"
  "examples/CheckIIDContinuousGaussianPACBayes.lean"
  "examples/CheckIIDContinuousGaussianGridPACBayes.lean"
  "examples/CheckDyadicEpochCS.lean"
  "examples/CheckDyadicEpochPSeriesCS.lean"
  "examples/CheckCramerRao.lean"
  "examples/CheckExponentialFamily.lean"
  "examples/CheckMarkovRisk.lean"
  "examples/CheckMarkovPACBayes.lean"
  "examples/CheckTrajectoryPACBayes.lean"
  "examples/CheckStationaryPoissonPACBayes.lean"
  "examples/CheckStationaryPoissonContraction.lean"
  "examples/CheckStationaryPoissonDepthSelection.lean"
  "examples/CheckStationaryTargetPolicyOPE.lean"
  "examples/CheckDynamicTargetPolicyComparator.lean"
  "examples/CheckTargetPathChangeOfMeasure.lean"
  "examples/CheckTrajectoryEmpiricalBernsteinPACBayesCountableInformative.lean"
  "examples/CheckForwardBesselPACBayesIID.lean"
  "examples/CheckForwardBesselPACBayesIIDInformative.lean"
  "examples/CheckStationaryPoissonRobustCandidate.lean"
  "examples/CheckEmpiricalTransitionConfidence.lean"
  "examples/CheckEmpiricalStationaryCatalog.lean"
  "examples/CheckEmpiricalStationaryCatalogInformative.lean"
  "examples/CheckContinuousMeasurableTrajectoryGaussianWitness.lean"
  "examples/CheckEmpiricalBernsteinBoundaryWitnessBattery.lean"
  "examples/CheckRandomRefreshLoadReceipt.lean"
  "FormalSLT/Applications/BrierMonitorSyntheticProofOfLifeReceipt.lean"
)

fail=0

echo "== headline witness-quality gate =="
for f in "${HEADLINE_WITNESSES[@]}"; do
  verdict="$(classify_witness "$f")"
  case "$verdict" in
    CONCRETE) echo "  ok   (concrete)  $f" ;;
    FAKE)
      echo "  FAIL (check-only) $f" >&2
      echo "        a headline witness must instantiate the theorem on explicit" >&2
      echo "        data, not just #check / #print axioms." >&2
      fail=1
      ;;
    MISSING)
      echo "  FAIL (missing)    $f" >&2
      fail=1
      ;;
    NONE)
      echo "  FAIL (empty)      $f  (no #check and no concrete decl)" >&2
      fail=1
      ;;
    *)
      echo "  FAIL (parser)     $f  (unexpected verdict: $verdict)" >&2
      fail=1
      ;;
  esac
done

# --- Fixtures: prove the detector actually discriminates. --------------------
echo "== detector fixtures =="
WORK="$(mktemp -d)"
trap 'rm -rf "$WORK"' EXIT

FAKE_FIX="$WORK/FixtureFake.lean"
{
  echo "-- A check-only file: must be classified FAKE."
  echo "#check Nat.add"
  echo "#print axioms Nat.add_comm"
} > "$FAKE_FIX"

COMMENT_ONLY_FIX="$WORK/FixtureCommentOnly.lean"
{
  echo "#check Demo.target"
  echo "-- theorem fake_receipt : Demo.Target := Demo.target"
  echo "/- def also_fake := Demo.target -/"
} > "$COMMENT_ONLY_FIX"

TRIVIAL_FIX="$WORK/FixtureTrivial.lean"
{
  echo "#check Demo.target"
  echo "theorem unrelated_arithmetic : (1 : Nat) + 1 = 2 := rfl"
  echo "#print axioms unrelated_arithmetic"
} > "$TRIVIAL_FIX"

CONCRETE_FIX="$WORK/FixtureConcrete.lean"
{
  echo "#check Demo.target"
  echo "-- A linked receipt: applies the independently audited target."
  echo "example : Demo.Target := Demo.target"
} > "$CONCRETE_FIX"

fake_verdict="$(classify_witness "$FAKE_FIX")"
comment_only_verdict="$(classify_witness "$COMMENT_ONLY_FIX")"
trivial_verdict="$(classify_witness "$TRIVIAL_FIX")"
concrete_verdict="$(classify_witness "$CONCRETE_FIX")"

if [ "$fake_verdict" = "FAKE" ]; then
  echo "  ok   check-only fixture detected as FAKE"
else
  echo "  FAIL check-only fixture classified $fake_verdict (expected FAKE)" >&2
  fail=1
fi

if [ "$comment_only_verdict" = "FAKE" ]; then
  echo "  ok   comment-only declaration fixture detected as FAKE"
else
  echo "  FAIL comment-only fixture classified $comment_only_verdict (expected FAKE)" >&2
  fail=1
fi

if [ "$trivial_verdict" = "FAKE" ]; then
  echo "  ok   unrelated trivial theorem fixture detected as FAKE"
else
  echo "  FAIL trivial theorem fixture classified $trivial_verdict (expected FAKE)" >&2
  fail=1
fi

if [ "$concrete_verdict" = "CONCRETE" ]; then
  echo "  ok   concrete fixture detected as CONCRETE"
else
  echo "  FAIL concrete fixture classified $concrete_verdict (expected CONCRETE)" >&2
  fail=1
fi

if [ "$fail" -ne 0 ]; then
  echo "witness-quality gate FAILED" >&2
  exit 1
fi

echo "== empirical-Bernstein boundary cross-language mirror =="
python3 "$ROOT/scripts/verify_empirical_bernstein_boundary_witnesses.py"

echo "witness-quality gate passed: all headline witnesses have linked executable receipts"
