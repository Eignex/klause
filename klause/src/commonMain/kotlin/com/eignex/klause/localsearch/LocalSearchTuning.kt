package com.eignex.klause.localsearch

// Fixed non-heuristic local-search constants: yield/cancellation batching cadences, work calibration,
// initial buffer capacities, and diagnostic residual truncation caps.

// Elements one step of a resumable operation covers before it yields or polls for cancellation.
internal const val INITIALIZATION_BATCH: Int = 256
internal const val INITIAL_FACTOR_BATCH: Int = 256
internal const val LOCAL_SEARCH_OPERATION_BATCH: Int = 256
internal const val LOCAL_SEARCH_PROJECTION_BATCH: Int = 256
internal const val PARTITION_SEQUENCE_BATCH: Int = 256
internal const val BOOLEAN_REPAIR_CANCEL_BATCH: Int = 256

// Cancellation polls of the walks: polls cancellation at least every LS_CANCEL_CHECK_INTERVAL steps and resumes
// if not cancelled.
internal const val LS_CANCEL_CHECK_INTERVAL: Int = 1024

// The optimize loop shrinks its poll window toward this, so the deadline holds within about this margin.
internal const val LS_CANCEL_CHECK_TARGET_MS: Long = 50

// A power of two: it masks the countdown.
internal const val LS_CANCEL_CLOCK_STRIDE: Int = 16

// Loose enough that a normally tuned window never trips it.
internal const val LS_CANCEL_OVERRUN_FACTOR: Long = 4

// Graph visits of the Boolean repair closure that cost one unit of work.
internal const val BOOLEAN_REPAIR_VISITS_PER_WORK: Long = 128_000L

// Initial sizes of growing buffers.
internal const val MOVE_SINK_INITIAL_CAPACITY: Int = 16
internal const val MOVE_DELTAS_INITIAL_ENTRIES: Int = 16
internal const val CHANNELING_SINK_INITIAL_PARTS: Int = 4
internal const val REAL_MOVE_INITIAL_PARTNERS: Int = 4

// Size of a recorded residual: entries beyond these caps are omitted from diagnostics and counted as omitted.
internal const val RESIDUAL_MAX_FACTORS: Int = 8
internal const val RESIDUAL_MAX_COORDINATES: Int = 16
internal const val RESIDUAL_MAX_SCALAR_BITS: Int = 256

// Every heuristic tuning constant of local search, carried on LocalSearchEngine / LocalSearchState so lab sweeps
// can override individual values via .copy(...) without touching defaults or adding public options.
@Suppress("LongParameterList")
internal data class LocalSearchTuning(
    // Hundreds of implied rows then weigh about as much as a handful of structural ones, so early descent follows
    // the real feasible region.
    val impliedFactorInitialWeight: Double = 0.1,
    // Short windows favour early schedules and can keep the resource profile dense; wider scheduling domains are
    // truncated to `[min, min + scheduleWindow - 1]` for local search.
    val scheduleWindow: Long = 1L shl 20,
    // Values drawn from a domain too wide to walk; sampling stops after this many draws.
    val wideDomainDraws: Int = 16,
    // Bits of the widest anchored draw: values within about a million of the anchor.
    val anchoredDrawBits: Int = 20,
    // Captured candidates hold one assignment copy each, so a batch stays small whatever the objective would accept;
    // remaining candidates are scored in subsequent batches.
    val scoredObjectiveMaxBatch: Int = 64,
    // Repairs of a defined variable or defined Boolean through its definition: four shared tiers cap recursion depth,
    // emitted alternatives per step, narrow domain/position scans, and wide fold/visit/occurrence scans; exceeding any
    // tier stops generating further compound repair moves for that proposal while keeping direct moves.
    val repairMaxDepth: Int = 16,
    val repairMaxAlternatives: Int = 4,
    val repairSmallScan: Int = 32,
    val repairWideScan: Int = 64,
    // Graph visits per compound Boolean-definition repair fold; exceeding stops generating that compound move.
    val booleanDefinitionMaxVisits: Int = 128,
    // Real-set moves between scheduled re-summations of the rows over continuous columns.
    val realRefreshInterval: Int = 4096,
    // Newton steps on the reals that equations compute; stops after these rounds and returns with the remaining
    // residual.
    val realEquationNewtonRounds: Int = 12,
    // Ordinary steps an open side reaches in one move.
    val realMoveOpenReach: Double = 8.0,
    // Ratio between the successive step lengths tried along a line.
    val realMoveStepRatio: Double = 4.0,
    // Samples and caps of the move-source catalog; exceeding stops generating further candidates for that pick.
    val defaultViolatedSample: Int = 4,
    val defaultFrontierCap: Int = 32,
    val defaultSatisfiedSample: Int = 4,
    val defaultElectedCap: Int = 8,
    val defaultArgminVars: Int = 8,
    val defaultStallSwapCap: Int = 16,
    val defaultPairSwapCap: Int = 8,
    // Candidate values of an argmin jump on a wide domain; stops scanning/drawing once reached.
    val argminMaxSatisfiedBreakpoints: Int = 8,
    val argminFallbackRandomTries: Int = 6,
    // Candidate values sampled per wide integer variable during greedy initialization; wider domains draw randomly.
    val greedyInitMaxTries: Int = 16,
    // Largest geometric step seeded per leaf var during functional-objective descent; stops doubling past this step.
    val objectiveSeedMaxStep: Int = 4096,
    // Rejection-sampling attempts allowed per requested swap; stops searching for more swaps once reached.
    val stallSwapAttemptsPerSwap: Int = 4,
    // Partition relocations offered per call, and the attempts allowed for them; stops proposing once reached.
    val partitionRelocationProposals: Int = 4,
    val partitionRelocationAttempts: Int = 24,
) {
    init {
        validateCoreAndRepairs()
        validateRealsAndSources()
    }

    private fun validateCoreAndRepairs() {
        require(impliedFactorInitialWeight.isFinite() && impliedFactorInitialWeight > 0.0) {
            "impliedFactorInitialWeight must be positive"
        }
        require(scheduleWindow >= 1L) { "scheduleWindow must be positive" }
        require(wideDomainDraws >= 1) { "wideDomainDraws must be positive" }
        require(anchoredDrawBits in 0..61) { "anchoredDrawBits must be in [0, 61]" }
        require(scoredObjectiveMaxBatch >= 1) { "scoredObjectiveMaxBatch must be positive" }
        require(repairMaxDepth >= 0) { "repairMaxDepth must be non-negative" }
        require(repairMaxAlternatives >= 1) { "repairMaxAlternatives must be positive" }
        require(repairSmallScan >= 1) { "repairSmallScan must be positive" }
        require(repairWideScan >= 1) { "repairWideScan must be positive" }
        require(booleanDefinitionMaxVisits >= 0) { "booleanDefinitionMaxVisits must be non-negative" }
    }

    private fun validateRealsAndSources() {
        require(realRefreshInterval >= 1) { "realRefreshInterval must be positive" }
        require(realEquationNewtonRounds >= 0) { "realEquationNewtonRounds must be non-negative" }
        require(realMoveOpenReach.isFinite() && realMoveOpenReach > 0.0) { "realMoveOpenReach must be positive" }
        require(realMoveStepRatio.isFinite() && realMoveStepRatio > 1.0) {
            "realMoveStepRatio must be greater than 1"
        }
        require(defaultViolatedSample >= 1) { "defaultViolatedSample must be positive" }
        require(defaultFrontierCap >= 1) { "defaultFrontierCap must be positive" }
        require(defaultSatisfiedSample >= 1) { "defaultSatisfiedSample must be positive" }
        require(defaultElectedCap >= 1) { "defaultElectedCap must be positive" }
        require(defaultArgminVars >= 1) { "defaultArgminVars must be positive" }
        require(defaultStallSwapCap >= 1) { "defaultStallSwapCap must be positive" }
        require(defaultPairSwapCap >= 1) { "defaultPairSwapCap must be positive" }
        require(argminMaxSatisfiedBreakpoints >= 0) { "argminMaxSatisfiedBreakpoints must be non-negative" }
        require(argminFallbackRandomTries >= 0) { "argminFallbackRandomTries must be non-negative" }
        require(greedyInitMaxTries >= 1) { "greedyInitMaxTries must be positive" }
        require(objectiveSeedMaxStep >= 1) { "objectiveSeedMaxStep must be positive" }
        require(stallSwapAttemptsPerSwap >= 1) { "stallSwapAttemptsPerSwap must be positive" }
        require(partitionRelocationProposals >= 0) { "partitionRelocationProposals must be non-negative" }
        require(partitionRelocationAttempts >= 0) { "partitionRelocationAttempts must be non-negative" }
    }

    companion object {
        val DEFAULT = LocalSearchTuning()
    }
}
