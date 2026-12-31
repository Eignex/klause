package com.eignex.klause.backtrack

// Fixed non-heuristic backtracking constants: per-operation work charges and initial growing-table capacity.

// Root learned retirement work charged per capture.
internal const val RETIREMENT_CAPTURE_WORK: Long = 2L

// Work charged per step when capturing, checking and admitting binary implications from root probes.
internal const val PROBE_IMPLICATION_CAPTURE_WORK: Int = 16
internal const val PROBE_IMPLICATION_REASON_WORK: Int = 5
internal const val PROBE_IMPLICATION_ADMISSION_WORK: Int = 8

// Initial cube-table capacity for parity inprocessing; grows dynamically.
internal const val PARITY_INITIAL_TABLE_CAPACITY: Int = 256

// Work steps charged during parity remainder subset weakening: 16 entry or bucket-scan steps earn one
// inprocessing work unit, and each direct subset hash probe counts as 4 steps (matching the 1/4-unit
// per-clause remainder-table recording charge).
internal const val PARITY_SUBSET_SCAN_STEPS_PER_WORK: Int = 16
internal const val PARITY_SUBSET_PROBE_WORK_STEPS: Int = 4

// Structural upper bound on XOR cube width whose full truth table fits in one 64-bit Long word (2^6 = 64).
internal const val PARITY_MAX_CUBE_WIDTH: Int = 6

// Luby restart unit for model-supplied search-annotation parameters, matching `BacktrackPresets.conflictDriven` so
// annotation-guided search escapes stuck static subtrees, exchanges clauses and incumbents at restart boundaries,
// and participates in portfolio reseeding when plateaued.
internal const val ANNOTATION_LUBY_RESTART_BASE: Long = 256L

// Every heuristic tuning constant of the backtracking search outside its params types, carried on BacktrackSolver so
// lab sweeps can override individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class BacktrackTuning(
    // Learned store reductions: first reduction runs after learnedReductionInterval conflicts and each subsequent
    // reduction lengthens the interval by the same increment.
    val learnedCapAdmissionDivisor: Int = 10,
    val learnedReductionInterval: Long = 300L,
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
    // Conflict-funded ordinary inprocessing:
    // - `inprocessingInitialWork` (8_192, matching `rootLiteralLimit`) funds one default root-literal slice up front
    //   so small models and early root imports run immediately.
    // - `inprocessingWorkPerConflict` (32, matching `rootLiteralLimit / 256` and ~1% of `PROPAGATION_WORK_PER_NODE`)
    //   earns 32 visits per search conflict so low-conflict, high-restart CP runs (measured on Fischer and
    //   collaborative-construction models) cannot spend hundreds of visits per failure.
    // - `inprocessingMinConflictSliceWork` (1_024, matching `subsumptionIndexClauses` and `rootLiteralLimit / 8`)
    //   waits until at least 32 conflicts of earned work have accumulated after the initial slice; being below the
    //   threshold or exceeding the earned allowance defers optional passes to a later restart or safe root without
    //   losing deductions.
    val inprocessingInitialWork: Long = 8_192L,
    val inprocessingWorkPerConflict: Long = 32L,
    val inprocessingMinConflictSliceWork: Long = 1_024L,
    // Subsumption: caps clauses indexed in one slice; the round-robin cursor continues on the next restart.
    val subsumptionIndexClauses: Int = 1024,
    // Parity inprocessing: default work cap when BacktrackParams.inprocessingRootWork is unlimited (Long.MAX_VALUE),
    // and parityMaxBytes (per-component scratch limit and total attached Gaussian XOR byte cap); exceeding aborts the
    // pass or skips attaching further Gaussian XOR components (leaving clauses to normal CDCL/CP). Learned binaries
    // past parityMaxLearnedBinaryScan are omitted from parity cube extraction. Clauses wider than
    // parityMaxClauseWidth (up to 6, matching one 64-bit truth-table word covering plain 4..6-literal XOR cubes and
    // up to 3-camouflaged 3-XORs) are skipped and left to normal CDCL/CP.
    val parityWorkCap: Long = 4_194_304L,
    val parityMaxBytes: Long = 4L * 1024L * 1024L,
    val parityMaxLearnedBinaryScan: Int = 256,
    val parityMaxClauseWidth: Int = 6,
    // Share of the effective root LP work allowance (`rootWorkLimit / lpVerifyWorkDivisor`, 2_000_000 ops at default
    // `rootMaxWork = 200_000_000`) granted to admitting a pooled or previous candidate (pin check, discrete float rows,
    // and real completion). Exceeding drops that initial candidate without adopting it and starts search normally.
    val lpVerifyWorkDivisor: Long = 100L,
    // Clause primal: private repairs that propose models of an all-clause problem to the search.
    // Work-funded from the solve: the primal starts with `clausePrimalInitialWork` node equivalents (one default
    // portfolio slice, so small all-clause problems can seed an incumbent up front) and earns one more node
    // equivalent for every `clausePrimalWorkDivisor` node equivalents of non-primal solve work (asymptotically at
    // most 1 / (1 + clausePrimalWorkDivisor) of total solve work). Exceeding the current allowance pauses the primal
    // and yields to root/traversal without ending it; it resumes once the solve earns more work.
    val clausePrimalInitialWork: Long = 5_000L,
    val clausePrimalWorkDivisor: Long = 2L,
    // Upper bound on variables/candidates scanned by LP branching and indexed by directional history; exceeding skips
    // LP branching or ignores additional directional-history candidates and falls back to the baseline selector.
    val lpGuidanceMaxCandidates: Int = 8192,
    // Directional history: observations beyond directionalHistoryMaxDepth are ignored, keeping baseline ordering.
    val directionalHistoryMaxDepth: Int = 128,
    // Checked directional history: the divisor of the engine's solve work its probes may spend, and the least
    // allowance a probe starts with (upper-bounded by the active node LP probe allowance). Exceeding skips
    // checked-history probing and keeps baseline variable/value order.
    val checkedHistoryWorkShare: Long = 32L,
    val checkedHistoryMinWork: Long = 16_384L,
    // Feasibility pump: exceeding rounds or restarts ends the pump and returns null; exceeding storage caps declines
    // caching/reusing pump relaxation preparation and rebuilds per step.
    val pumpRounds: Int = 20,
    val pumpMaxRestarts: Int = 8,
    // Flips per perturbation are this plus a random amount up to it.
    val pumpMinFlip: Int = 3,
    val pumpAssemblyMaxStorageUnits: Long = 262_144L,
    val pumpComponentStorageBytes: Long = 16L * 1024L * 1024L,
    // The BacktrackParams fields set through `--tune backtrack.<key>=<value>`, by key. A field without an entry keeps
    // each arm's configured value.
    val paramEdits: Map<String, (BacktrackParams) -> BacktrackParams> = emptyMap(),
) {
    fun applyParamEdits(params: BacktrackParams): BacktrackParams =
        paramEdits.values.fold(params) { edited, edit -> edit(edited) }

    init {
        validateInprocessingAndPrimal()
        validateLpAndSelector()
    }

    private fun validateInprocessingAndPrimal() {
        require(learnedCapAdmissionDivisor >= 1) { "learnedCapAdmissionDivisor must be positive" }
        require(learnedReductionInterval >= 1L) { "learnedReductionInterval must be positive" }
        require(learnedIdleRetiredPerMille in 0..1000) { "learnedIdleRetiredPerMille must be in [0, 1000]" }
        require(probeNeighborhoodClauses >= 0) { "probeNeighborhoodClauses must be non-negative" }
        require(probeNeighborhoodLiterals >= 0) { "probeNeighborhoodLiterals must be non-negative" }
        require(rootLiteralLimit >= 1) { "rootLiteralLimit must be positive" }
        require(probeImplicationLimit >= 0) { "probeImplicationLimit must be non-negative" }
        require(inprocessingInitialWork >= 0L) { "inprocessingInitialWork must be non-negative" }
        require(inprocessingWorkPerConflict >= 0L) { "inprocessingWorkPerConflict must be non-negative" }
        require(inprocessingMinConflictSliceWork >= 0L) { "inprocessingMinConflictSliceWork must be non-negative" }
        require(subsumptionIndexClauses >= 1) { "subsumptionIndexClauses must be positive" }
        require(parityWorkCap >= 0L) { "parityWorkCap must be non-negative" }
        require(parityMaxBytes >= 0L) { "parityMaxBytes must be non-negative" }
        require(parityMaxLearnedBinaryScan >= 0) { "parityMaxLearnedBinaryScan must be non-negative" }
        require(parityMaxClauseWidth in 2..PARITY_MAX_CUBE_WIDTH) {
            "parityMaxClauseWidth must be in 2..$PARITY_MAX_CUBE_WIDTH"
        }
        require(lpVerifyWorkDivisor >= 1L) { "lpVerifyWorkDivisor must be positive" }
        require(clausePrimalInitialWork >= 0L) { "clausePrimalInitialWork must be non-negative" }
        require(clausePrimalWorkDivisor >= 1L) { "clausePrimalWorkDivisor must be positive" }
    }

    private fun validateLpAndSelector() {
        require(lpGuidanceMaxCandidates >= 0) { "lpGuidanceMaxCandidates must be non-negative" }
        require(directionalHistoryMaxDepth >= 0) { "directionalHistoryMaxDepth must be non-negative" }
        require(checkedHistoryWorkShare >= 1L) { "checkedHistoryWorkShare must be positive" }
        require(checkedHistoryMinWork >= 0L) { "checkedHistoryMinWork must be non-negative" }
        require(pumpRounds >= 0) { "pumpRounds must be non-negative" }
        require(pumpMaxRestarts >= 0) { "pumpMaxRestarts must be non-negative" }
        require(pumpMinFlip >= 1) { "pumpMinFlip must be positive" }
        require(pumpAssemblyMaxStorageUnits >= 0L) { "pumpAssemblyMaxStorageUnits must be non-negative" }
        require(pumpComponentStorageBytes >= 0L) { "pumpComponentStorageBytes must be non-negative" }
    }

    companion object {
        val DEFAULT = BacktrackTuning()
    }
}
