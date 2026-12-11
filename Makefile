sweep:
	python3 compiler/compile.py --sweep compiler/specs/

# Build the library.
build:
	lake build FormalSLT

# Type-check every example and tutorial (the same loop CI runs).
examples:
	lake build FormalSLT.Applications
	@for f in $$(find examples -name '*.lean' | sort); do \
		echo "$$f"; \
		lake env lean "$$f" || exit 1; \
	done

# Type-check just the getting-started tutorials.
tutorials:
	@for f in $$(find examples/tutorials -name '*.lean' | sort); do \
		echo "$$f"; \
		lake env lean "$$f" || exit 1; \
	done

# Build and type-check the complete twenty-state application slice.
verify-random-refresh-load:
	lake build FormalSLT.Applications
	@for f in \
		examples/CheckRandomRefreshLoadModel.lean \
		examples/CheckRandomRefreshLoadCertificate.lean \
		examples/CheckRandomRefreshLoadPath.lean \
		examples/CheckRandomRefreshLoadReceipt.lean \
		examples/CheckRandomRefreshLoadAdaptiveSelection.lean \
		examples/CheckRandomRefreshLoadBaselines.lean \
		examples/CheckRandomRefreshLoadOracleCertificate.lean \
		examples/CheckRandomRefreshLoadApplication.lean; do \
		echo "$$f"; \
		lake env lean "$$f" || exit 1; \
	done

# Regenerate the concept-keyed searchable theorem index (docs/INDEX.html, docs/INDEX.md).
index:
	python3 scripts/generate_proof_frontier_manifest.py
	python3 scripts/generate_theorem_index.py

# Check the candidate v0.2 signatures and exact v0.1 example compatibility.
api:
	bash scripts/check_public_api_snapshot.sh
	lake env lean examples/CheckShowcaseTheorems.lean
	lake env lean examples/CheckV01Usability.lean
	bash scripts/check_v01_tag_examples.sh

# Build a separate Lake package that consumes the four public topic imports.
downstream:
	cd tests/downstream && lake exe cache get && lake build Downstream

# Verify the Gibbs posterior example against StatsMLlib's Lean 4.35 pin.
statsmllib-gibbs:
	cd tests/statsmllib-gibbs && lake exe cache get \
	  Mathlib.Data.ENNReal.BigOperators Mathlib.Data.Real.Basic \
	  Mathlib.InformationTheory.KullbackLeibler.Basic Mathlib.MeasureTheory.MeasurableSpace.Invariants \
	  Mathlib.MeasureTheory.Measure.ProbabilityMeasure Mathlib.Probability.Martingale.OptionalStopping \
	  Mathlib.Probability.Moments.SubGaussian Mathlib.Probability.ProbabilityMassFunction.Integrals \
	  Mathlib.Probability.ProductMeasure Mathlib.Tactic && lake build GibbsExample

# Run the Python self-tests for repository audit tooling.
python-tests:
	python3 -m pytest -q tests

# Exercise deterministic release packaging and its fail-closed input checks.
# This target does not create a tag, release, deployment, or archival deposit.
verify-release-asset-packaging:
	python3 -m pytest -q tests/test_package_release_assets.py

# Regenerate exact rational tables for the controlled-queue preprocessing slice.
generate-controlled-queue-model:
	python3 scripts/generate_controlled_queue_model.py

# Fail immediately when generated data or its SHA-256 manifest is stale.
check-controlled-queue-model:
	python3 scripts/generate_controlled_queue_model.py --check

# Check generated-model freshness and arithmetic, then build and audit the
# controlled-queue model, score, contraction, confidence, OPE, and risk chain.
verify-controlled-queue-model: check-controlled-queue-model
	python3 -m pytest -q tests/test_generate_controlled_queue_model.py
	lake build FormalSLT.Applications.ControlledQueueData
	lake build FormalSLT.Applications.ControlledQueueReindex
	lake build FormalSLT.Applications.ControlledQueueTypedModel
	lake build FormalSLT.Applications.ControlledQueueTargetPolicyScores
	lake build FormalSLT.Applications.ControlledQueueContraction
	lake build FormalSLT.Applications.ControlledQueuePersistenceConfidence
	lake build FormalSLT.Applications.ControlledQueueRefreshUniqueness
	lake build FormalSLT.Applications.ControlledQueueOPECatalog
	lake build FormalSLT.Applications.ControlledQueueStructuredOPE
	lake build FormalSLT.Applications.ControlledQueueInvariantRisk
	lake build FormalSLT.Applications.ControlledQueueRefreshSensitivity
	lake build FormalSLT.Applications.ControlledQueueSharpStructuredOPE
	lake build FormalSLT.Applications.ControlledQueueSharpStructuredReceiptCore
	lake build FormalSLT.Applications.ControlledQueueSharpStructuredRetrospectiveReceipt
	lake env lean examples/CheckControlledQueueReindex.lean
	lake env lean examples/CheckControlledQueueTypedModel.lean
	lake env lean examples/CheckControlledQueueTargetPolicyScores.lean
	lake env lean examples/CheckControlledQueueContraction.lean
	lake env lean examples/CheckControlledQueuePersistenceConfidence.lean
	lake env lean examples/CheckControlledQueueRefreshUniqueness.lean
	lake env lean examples/CheckControlledQueueOPECatalog.lean
	lake env lean examples/CheckControlledQueueStructuredOPE.lean
	lake env lean examples/CheckControlledQueueInvariantRisk.lean
	lake env lean examples/CheckControlledQueueSharpStructuredOPE.lean
	lake env lean examples/CheckControlledQueueSharpStructuredReceiptCore.lean
	lake env lean examples/CheckControlledQueueSharpStructuredRetrospectiveReceipt.lean

# Regenerate the deterministic trace, counts, and trace SHA-256 manifest.
generate-controlled-queue-trace:
	python3 scripts/generate_controlled_queue_trace.py

# Check fresh generation, then independently replay every draw and causal update.
check-controlled-queue-trace:
	python3 scripts/generate_controlled_queue_trace.py --check
	python3 scripts/verify_controlled_queue_trace.py --check

# Run the byte/replay gate and its focused tamper and determinism tests.
verify-controlled-queue-trace: check-controlled-queue-trace
	python3 -m pytest -q tests/test_generate_controlled_queue_trace.py

# Regenerate the aligned known-kernel OPE receipt and generated Lean data.
generate-controlled-queue-known-kernel-receipt:
	python3 scripts/generate_controlled_queue_known_kernel_receipt.py

# Check exact bytes, provenance, independent arithmetic, and generated Lean.
check-controlled-queue-known-kernel-receipt:
	python3 scripts/generate_controlled_queue_known_kernel_receipt.py --check
	python3 scripts/verify_controlled_queue_known_kernel_receipt.py --check

# Run adversarial preprocessing tests and the checked Lean endpoint.
verify-controlled-queue-known-kernel-receipt: check-controlled-queue-known-kernel-receipt
	python3 -m pytest -q tests/test_generate_controlled_queue_known_kernel_receipt.py
	python3 -m pytest -q tests/test_controlled_queue_sharp_structured_retrospective_receipt.py
	lake build FormalSLT.Applications.ControlledQueueKnownKernelReceipt
	lake env lean examples/CheckControlledQueueKnownKernelReceipt.lean
	lake build FormalSLT.Applications.ControlledQueueSharpStructuredRetrospectiveReceipt
	lake env lean examples/CheckControlledQueueSharpStructuredRetrospectiveReceipt.lean

# Replay the synthetic Brier-monitor arithmetic and its independent verifier.
generate-brier-monitor-synthetic-receipt:
	python3 scripts/generate_brier_monitor_synthetic_receipt.py

check-brier-monitor-synthetic-receipt:
	python3 scripts/generate_brier_monitor_synthetic_receipt.py --check
	python3 scripts/verify_brier_monitor_synthetic_receipt.py --check

verify-brier-monitor-synthetic-receipt: check-brier-monitor-synthetic-receipt
	python3 -m pytest -q tests/test_brier_monitor_synthetic_receipt.py

# Validate the prospective real-data Brier monitor preregistration and fail if
# any declared fresh stream, receipt, manifest, or generated Lean output
# exists. This target downloads nothing.
check-gjp-brier-protocol:
	python3 scripts/check_gjp_brier_protocol.py

verify-gjp-brier-protocol: check-gjp-brier-protocol
	python3 -m pytest -q tests/test_gjp_brier_protocol.py

# Digest-verify the pinned Good Judgment Project inputs into a directory
# outside the repository. Requires network access and GJP_INPUT_DIR.
fetch-gjp-brier-inputs:
	python3 scripts/fetch_gjp_brier_inputs.py --out "$(GJP_INPUT_DIR)"

# Regenerate the compact Lean arithmetic inputs from an external replay.
# Requires GJP_REPLAY_DIR containing the canonical stream and receipt JSON.
generate-gjp-brier-lean-data:
	python3 scripts/generate_gjp_brier_lean_data.py \
		--stream "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-stream.json" \
		--receipt "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-receipt.json"
	python3 scripts/generate_gjp_brier_lean_path.py \
		--stream "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-stream.json" \
		--receipt "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-receipt.json"

# Check the external replay binding, generated bytes, and kernel-checked
# arithmetic. This does not discharge named-path good-event membership.
verify-gjp-brier-lean-arithmetic:
	python3 scripts/generate_gjp_brier_lean_data.py \
		--stream "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-stream.json" \
		--receipt "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-receipt.json" \
		--check
	lake build FormalSLT.Applications.GJPBrierMonitorReplayReceipt
	lake env lean examples/CheckGJPBrierMonitorReplayReceipt.lean

# Check every pathwise generated module sequentially to cap peak memory, then
# verify the full score/path theorem instance and explicit event-mass result.
verify-gjp-brier-lean-path:
	python3 scripts/generate_gjp_brier_lean_data.py \
		--stream "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-stream.json" \
		--receipt "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-receipt.json" \
		--check
	python3 scripts/generate_gjp_brier_lean_path.py \
		--stream "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-stream.json" \
		--receipt "$(GJP_REPLAY_DIR)/gjp-brier-monitor-v1-receipt.json" \
		--check
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPathDataBase
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPathDataConstantTrainBaseRate
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPathDataFirstWeekMean
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPathDataFinalConsensusMedian
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPathDataExtremizedFinalConsensus
	lake build FormalSLT.Applications.GJPBrierMonitorReplayPath
	lake env lean examples/CheckGJPBrierMonitorReplayPath.lean

# Issue the compact public receipt and display trace from an independently
# verified external replay. Requires GJP_REPLAY_DIR.
issue-gjp-compact-certificate:
	python3 scripts/formalslt_certificate.py issue \
		--artifacts "$(GJP_REPLAY_DIR)" \
		--run-lean

# Fast normal check: canonical receipt, hash-bound trace, source digests, and
# one focused Lean checker. It does not repeat the raw 300 MB source replay.
verify-gjp-compact-certificate:
	python3 scripts/formalslt_certificate.py verify
	node --check docs/site/monitor/monitor.js

# Replay the tracked occupancy prediction table and check its bound in Lean.
replay-uci357-brier:
	lake build FormalSLT.Applications.CompactHalfTiltBrierCertificate
	./bin/formalslt verify \
		applications/brier_monitor/generated/uci357-certificate-v1/certificate.json \
		--protocol applications/brier_monitor/uci357-certificate-protocol-v1.json \
		--data applications/brier_monitor/generated/uci357-monitor-predictions-v1.csv

# Exercise the public profile registry and compact certificate CLI without
# repeating the raw-data replay.
verify-formalslt-cli:
	./bin/formalslt profiles
	./bin/formalslt verify docs/site/monitor/gjp-certificate-v1.json --skip-lean
	python3 -m pytest -q tests/test_formalslt_cli.py

# Validate the prospective structured-OPE preregistration and fail if any
# declared fresh trace, receipt, manifest, or generated Lean output exists.
check-controlled-queue-structured-ope-protocol:
	python3 scripts/check_controlled_queue_structured_ope_protocol.py

# Verify the exact pre-registration OSF upload bytes. This check is offline and
# does not register a project, fetch a beacon, or generate prospective data.
check-controlled-queue-structured-ope-registration-binding:
	python3 scripts/build_controlled_queue_code_freeze_binding.py --check

# Run the fail-closed schema/binding/chronology mutation suite. This target
# never fetches a beacon or generates a trace.
verify-controlled-queue-structured-ope-protocol: check-controlled-queue-structured-ope-protocol
	python3 -m pytest -q tests/test_check_controlled_queue_structured_ope_protocol.py

# Verify the complete pre-beacon code freeze without fetching evidence or
# creating any prospective output. The two Lean streams exercise both future
# generated-data branches using local, already-observed arithmetic fixtures.
verify-controlled-queue-structured-ope-code-freeze: \
	verify-controlled-queue-structured-ope-protocol \
	check-controlled-queue-structured-ope-registration-binding
	python3 -m py_compile \
		scripts/build_controlled_queue_code_freeze_binding.py \
		scripts/generate_controlled_queue_prospective_trace.py \
		scripts/verify_controlled_queue_prospective_trace.py \
		scripts/generate_controlled_queue_prospective_receipt.py \
		scripts/verify_controlled_queue_prospective_receipt.py
	python3 -m pytest -q \
		tests/test_build_controlled_queue_code_freeze_binding.py \
		tests/test_generate_controlled_queue_prospective_trace.py \
		tests/test_verify_controlled_queue_prospective_trace.py \
		tests/test_generate_controlled_queue_prospective_receipt.py \
		tests/test_verify_controlled_queue_prospective_receipt.py
	env LEAN_NUM_THREADS=2 lake build \
		FormalSLT.Applications.ControlledQueueSharpStructuredReceiptCore
	env LEAN_NUM_THREADS=2 lake env lean \
		examples/CheckControlledQueueSharpStructuredReceiptCore.lean
	python3 -c 'import runpy,sys; from fractions import Fraction; d=runpy.run_path("tests/test_generate_controlled_queue_prospective_receipt.py"); g=d["generator"]; r=d["_minimal_render_receipt"](); assert Fraction(r["reporting_rows"][0]["total_certified_rhs"]["rational"]) >= g.PRIMARY_THRESHOLD; sys.stdout.buffer.write(g.render_lean(r))' | \
		env LEAN_NUM_THREADS=2 lake env lean -DmaxErrors=20 /dev/stdin
	python3 -c 'import json,runpy,sys; from fractions import Fraction; from pathlib import Path; d=runpy.run_path("tests/test_generate_controlled_queue_prospective_receipt.py"); g=d["generator"]; h=json.loads(Path("applications/controlled_queue/generated/trace-v1-counts.json").read_text())["counts"]["edge_counts"]; r=d["_minimal_render_receipt"](histogram=h); assert Fraction(r["reporting_rows"][0]["total_certified_rhs"]["rational"]) < g.PRIMARY_THRESHOLD; sys.stdout.buffer.write(g.render_lean(r))' | \
		env LEAN_NUM_THREADS=2 lake env lean -DmaxErrors=20 /dev/stdin
	python3 scripts/check_controlled_queue_structured_ope_protocol.py

# Verify the authorized post-beacon artifacts in their required order. This
# target is expected to fail before the immutable registration, evidence, and
# single prospective generation exist; it never generates or overwrites them.
verify-controlled-queue-structured-ope-prospective-receipt:
	python3 scripts/generate_controlled_queue_prospective_trace.py --check
	python3 scripts/verify_controlled_queue_prospective_trace.py
	python3 scripts/generate_controlled_queue_prospective_receipt.py --check
	python3 scripts/verify_controlled_queue_prospective_receipt.py
	env LEAN_NUM_THREADS=2 lake env lean \
		FormalSLT/Applications/ControlledQueueProspectiveStructuredOPEData.lean

.PHONY: sweep build examples tutorials verify-random-refresh-load index api downstream statsmllib-gibbs python-tests \
	verify-release-asset-packaging \
	generate-controlled-queue-model check-controlled-queue-model verify-controlled-queue-model \
	generate-controlled-queue-trace check-controlled-queue-trace verify-controlled-queue-trace \
	generate-controlled-queue-known-kernel-receipt \
	check-controlled-queue-known-kernel-receipt \
	verify-controlled-queue-known-kernel-receipt \
	generate-brier-monitor-synthetic-receipt \
	check-brier-monitor-synthetic-receipt \
	verify-brier-monitor-synthetic-receipt \
	check-gjp-brier-protocol \
	verify-gjp-brier-protocol \
	fetch-gjp-brier-inputs \
	generate-gjp-brier-lean-data \
	verify-gjp-brier-lean-arithmetic \
	verify-gjp-brier-lean-path \
	issue-gjp-compact-certificate \
	verify-gjp-compact-certificate \
	replay-uci357-brier \
	verify-formalslt-cli \
	check-controlled-queue-structured-ope-protocol \
	check-controlled-queue-structured-ope-registration-binding \
	verify-controlled-queue-structured-ope-protocol \
	verify-controlled-queue-structured-ope-code-freeze \
	verify-controlled-queue-structured-ope-prospective-receipt
