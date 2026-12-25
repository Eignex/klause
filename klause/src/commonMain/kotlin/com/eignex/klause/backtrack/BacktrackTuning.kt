package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.lp.DEFAULT_LP_BRANCH_MIN_SCORE

// Fixed non-heuristic backtracking constants: cross-engine work-unit calibrations, per-operation work charges,
// and initial growing-table capacity.

// Converts simplex and node-LP work to approximate CP-node cost for slice accounting.
internal const val LP_WORK_PER_NODE: Long = 600L

// Converts propagation visits to approximate CP-node cost without changing slice sizes.
internal const val PROPAGATION_WORK_PER_NODE: Long = 4_000L

// Root learned retirement work charged per capture.
internal const val RETIREMENT_CAPTURE_WORK: Long = 2L

// Work charged per step when capturing, checking and admitting binary implications from root probes.
internal const val PROBE_IMPLICATION_CAPTURE_WORK: Int = 16
internal const val PROBE_IMPLICATION_REASON_WORK: Int = 5
internal const val PROBE_IMPLICATION_ADMISSION_WORK: Int = 8

// Initial cube-table capacity for parity inprocessing; grows dynamically.
internal const val PARITY_INITIAL_TABLE_CAPACITY: Int = 256

// Every heuristic tuning constant of the backtracking search outside its params types, carried on BacktrackSolver so
// lab sweeps can override individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class BacktrackTuning(
    // Learned store reductions.
    val learnedCapAdmissionDivisor: Int = 10,
    val learnedFirstReductionConflicts: Long = 300L,
    val learnedReductionIntervalIncrement: Long = 300L,
    val learnedIdleRetiredPerMille: Int = 750,
    // Root inprocessing: probeNeighborhoodClauses caps learned clauses loaded into one probe neighborhood; longer
    // learned clauses past probeNeighborhoodLiterals are skipped; exceeding rootLiteralLimit ends the current root
    // simplification/vivification/subsumption/probe slice and resumes on the next pass (skipping single clauses wider
    // than the limit).
    val probeNeighborhoodClauses: Int = 16,
    val probeNeighborhoodLiterals: Int = 8,
    val rootLiteralLimit: Int = 8192,
    // Binary implications admitted from root probes (exceeding stops admitting further implications while
    // failed-literal units still run).
    val probeImplicationLimit: Int = 64,
    // Subsumption: caps clauses indexed in one slice; the round-robin cursor continues on the next restart.
    val subsumptionIndexClauses: Int = 1024,
    // Parity inprocessing: exceeding work, scratch-byte, or attach-byte caps aborts the pass or skips attaching
    // further Gaussian XOR components (leaving clauses to normal CDCL/CP); learned binaries past
    // parityMaxLearnedBinaryScan are omitted from parity cube extraction.
    val parityWorkCap: Long = 4_194_304L,
    val parityMaxScratchBytes: Long = 4L * 1024L * 1024L,
    val parityMaxAttachBytes: Long = 4L * 1024L * 1024L,
    val parityMaxLearnedBinaryScan: Int = 256,
    // Caps admitting a pooled or previous candidate (pin check and real completion), composed with the run's own
    // token: it bounds a run with budget to spare whose completion runs away. Exceeding drops that initial candidate
    // without adopting it and starts search normally.
    val lpVerifyBudgetMillis: Long = 100L,
    // Clause primal: private repairs that propose models of an all-clause problem to the search.
    // Part of the remaining time the clause primal may use: one over this divisor. A run that states neither a
    // deadline nor a solve budget is limited by the active time alone.
    val clausePrimalTimeDivisor: Long = 2L,
    // Caps the clause primal's active time over the whole solve. Once reached the primal ends for good and the
    // traversal keeps the rest of the run. Under work scheduling no clock ends it.
    val clausePrimalActiveMillis: Long = 5_000L,
    // Time one call may take when its caller states none. The primal pauses there and the next call resumes it.
    val clausePrimalDefaultCallMillis: Long = 2_500L,
    // Time one polishing pass may take. It pauses there and the next call resumes it.
    val clausePrimalPolishingBudgetMillis: Long = 100L,
    // Most variables with a cost the clause primal takes on. An objective with more is left to the traversal alone.
    val clausePrimalMaxCostVariables: Int = 64,
    // Below this a variable is effectively LP-integral or cost-free, so the configured selector decides
    // (default defined in `lp/LpGuidanceMargins.kt`).
    val lpBranchMinScore: Double = DEFAULT_LP_BRANCH_MIN_SCORE,
    // The per-decision scan is O(vars); above this variable count LP branching is skipped and the CP selector runs.
    val lpBranchScanCap: Int = 8192,
    // Best-bound tree search: exceeding lbTreeBudget ends root primal tree search and returns the best seed found;
    // exceeding rootCrashWorkLimit stops crash-basis construction and starts from the current/standard basis.
    val lbTreeBudget: Long = 256L,
    val rootCrashWorkLimit: Long = 100_000L,
    // Directional history: observations beyond the depth or candidate cap are ignored, keeping baseline ordering.
    val directionalHistoryMaxDepth: Int = 128,
    val directionalHistoryMaxCandidates: Int = 8192,
    // Checked directional history: the divisor of the engine's solve work its probes may spend, and the least
    // allowance a probe starts with and the most it gets. Exceeding skips checked-history probing and keeps baseline
    // variable/value order.
    val checkedHistoryWorkShare: Long = 32L,
    val checkedHistoryMinWork: Long = 16_384L,
    val checkedHistoryMaxWork: Long = 125_000L,
    // Feasibility pump: exceeding rounds or restarts ends the pump and returns null; exceeding storage caps declines
    // caching/reusing pump relaxation preparation and rebuilds per step.
    val pumpRounds: Int = 20,
    val pumpMaxRestarts: Int = 8,
    // Flips per perturbation are this plus a random amount up to it.
    val pumpMinFlip: Int = 3,
    val pumpAssemblyMaxStorageUnits: Long = 262_144L,
    val pumpComponentStorageBytes: Long = 16L * 1024L * 1024L,
    // Features of the regression variable selector.
    val regressionPropSquash: Double = 16.0,
    val regressionActivityDecay: Double = 0.95,
) {
    init {
        validateInprocessingAndPrimal()
        validateLpAndSelector()
    }

    private fun validateInprocessingAndPrimal() {
        require(learnedCapAdmissionDivisor >= 1) { "learnedCapAdmissionDivisor must be positive" }
        require(learnedFirstReductionConflicts >= 1L) { "learnedFirstReductionConflicts must be positive" }
        require(learnedReductionIntervalIncrement >= 0L) { "learnedReductionIntervalIncrement must be non-negative" }
        require(learnedIdleRetiredPerMille in 0..1000) { "learnedIdleRetiredPerMille must be in [0, 1000]" }
        require(probeNeighborhoodClauses >= 0) { "probeNeighborhoodClauses must be non-negative" }
        require(probeNeighborhoodLiterals >= 0) { "probeNeighborhoodLiterals must be non-negative" }
        require(rootLiteralLimit >= 1) { "rootLiteralLimit must be positive" }
        require(probeImplicationLimit >= 0) { "probeImplicationLimit must be non-negative" }
        require(subsumptionIndexClauses >= 1) { "subsumptionIndexClauses must be positive" }
        require(parityWorkCap >= 0L) { "parityWorkCap must be non-negative" }
        require(parityMaxScratchBytes >= 0L) { "parityMaxScratchBytes must be non-negative" }
        require(parityMaxAttachBytes >= 0L) { "parityMaxAttachBytes must be non-negative" }
        require(parityMaxLearnedBinaryScan >= 0) { "parityMaxLearnedBinaryScan must be non-negative" }
        require(lpVerifyBudgetMillis >= 0L) { "lpVerifyBudgetMillis must be non-negative" }
        require(clausePrimalTimeDivisor >= 1L) { "clausePrimalTimeDivisor must be positive" }
        require(clausePrimalActiveMillis >= 0L) { "clausePrimalActiveMillis must be non-negative" }
        require(clausePrimalDefaultCallMillis >= 0L) { "clausePrimalDefaultCallMillis must be non-negative" }
        require(clausePrimalPolishingBudgetMillis >= 0L) { "clausePrimalPolishingBudgetMillis must be non-negative" }
        require(clausePrimalMaxCostVariables >= 0) { "clausePrimalMaxCostVariables must be non-negative" }
    }

    private fun validateLpAndSelector() {
        require(lpBranchMinScore.isFinite() && lpBranchMinScore >= 0.0) { "lpBranchMinScore must be non-negative" }
        require(lpBranchScanCap >= 0) { "lpBranchScanCap must be non-negative" }
        require(lbTreeBudget >= 0L) { "lbTreeBudget must be non-negative" }
        require(rootCrashWorkLimit >= 1L) { "rootCrashWorkLimit must be positive" }
        require(directionalHistoryMaxDepth >= 0) { "directionalHistoryMaxDepth must be non-negative" }
        require(directionalHistoryMaxCandidates >= 0) { "directionalHistoryMaxCandidates must be non-negative" }
        require(checkedHistoryWorkShare >= 1L) { "checkedHistoryWorkShare must be positive" }
        require(checkedHistoryMinWork >= 0L) { "checkedHistoryMinWork must be non-negative" }
        require(checkedHistoryMaxWork >= 0L) { "checkedHistoryMaxWork must be non-negative" }
        require(pumpRounds >= 0) { "pumpRounds must be non-negative" }
        require(pumpMaxRestarts >= 0) { "pumpMaxRestarts must be non-negative" }
        require(pumpMinFlip >= 1) { "pumpMinFlip must be positive" }
        require(pumpAssemblyMaxStorageUnits >= 0L) { "pumpAssemblyMaxStorageUnits must be non-negative" }
        require(pumpComponentStorageBytes >= 0L) { "pumpComponentStorageBytes must be non-negative" }
        require(regressionPropSquash.isFinite() && regressionPropSquash > 0.0) {
            "regressionPropSquash must be positive"
        }
        require(regressionActivityDecay.isFinite() && regressionActivityDecay > 0.0 && regressionActivityDecay <= 1.0) {
            "regressionActivityDecay must be in (0, 1]"
        }
    }

    companion object {
        val DEFAULT = BacktrackTuning()
    }
}
