package com.eignex.klause.backtrack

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

// Structural upper bound on XOR cube width whose full truth table fits in one 64-bit Long word (2^6 = 64).
internal const val PARITY_MAX_CUBE_WIDTH: Int = 6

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
    // Subsumption: caps clauses indexed in one slice; the round-robin cursor continues on the next restart.
    val subsumptionIndexClauses: Int = 1024,
    // Parity inprocessing: default work cap when BacktrackParams.inprocessingRootWork is unlimited (Long.MAX_VALUE),
    // and parityMaxBytes (per-component scratch limit and total attached Gaussian XOR byte cap); exceeding aborts the
    // pass or skips attaching further Gaussian XOR components (leaving clauses to normal CDCL/CP). Learned binaries
    // past parityMaxLearnedBinaryScan are omitted from parity cube extraction. Clauses wider than
    // parityMaxClauseWidth (up to 6, matching one 64-bit truth-table word covering plain 4..6-literal XOR cubes and
    // up to 3-camouflaged 3-XORs) are skipped and left to normal CDCL/CP. parityScratchSubtableDivisor partitions
    // parityMaxBytes equally across the four concurrent scratch structures (wide cube table, clause buffer, folded
    // clause store, and secondary pair-queue batch); exceeding skips wide buffering/folding or flushes pair batches
    // while keeping peak scratch within parityMaxBytes. parityOccurrenceIndexDivisor caps the transient occurrence
    // index so it fits alongside the buffered clauses inside parityMaxBytes; exceeding skips gate folding.
    val parityWorkCap: Long = 4_194_304L,
    val parityMaxBytes: Long = 4L * 1024L * 1024L,
    val parityMaxLearnedBinaryScan: Int = 256,
    val parityMaxClauseWidth: Int = 6,
    val parityScratchSubtableDivisor: Long = 4L,
    val parityOccurrenceIndexDivisor: Long = 2L,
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
    // Best-bound tree search: exceeding lbTreeBudget ends root primal tree search and returns the best seed found;
    // exceeding rootCrashWorkLimit stops crash-basis construction and starts from the current/standard basis.
    val lbTreeBudget: Long = 256L,
    val rootCrashWorkLimit: Long = 100_000L,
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
    // Features of the regression variable selector.
    val regressionPropSquash: Double = 16.0,
    val regressionActivityDecay: Double = 0.95,
    // Optional overrides for low-level BacktrackParams inprocessing/probe/cleanup/batch micro-knobs, populated via
    // `--tune backtrack.<key>=<value>` so unset fields preserve each arm's curated defaults.
    val paramOverrides: BacktrackParamOverrides = BacktrackParamOverrides.NONE,
) {
    fun applyParamOverrides(params: BacktrackParams): BacktrackParams = paramOverrides.applyTo(params)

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
        require(subsumptionIndexClauses >= 1) { "subsumptionIndexClauses must be positive" }
        require(parityWorkCap >= 0L) { "parityWorkCap must be non-negative" }
        require(parityMaxBytes >= 0L) { "parityMaxBytes must be non-negative" }
        require(parityMaxLearnedBinaryScan >= 0) { "parityMaxLearnedBinaryScan must be non-negative" }
        require(parityMaxClauseWidth in 2..PARITY_MAX_CUBE_WIDTH) {
            "parityMaxClauseWidth must be in 2..$PARITY_MAX_CUBE_WIDTH"
        }
        require(parityScratchSubtableDivisor >= 1L) { "parityScratchSubtableDivisor must be positive" }
        require(parityOccurrenceIndexDivisor >= 1L) { "parityOccurrenceIndexDivisor must be positive" }
        require(lpVerifyWorkDivisor >= 1L) { "lpVerifyWorkDivisor must be positive" }
        require(clausePrimalInitialWork >= 0L) { "clausePrimalInitialWork must be non-negative" }
        require(clausePrimalWorkDivisor >= 1L) { "clausePrimalWorkDivisor must be positive" }
    }

    private fun validateLpAndSelector() {
        require(lpGuidanceMaxCandidates >= 0) { "lpGuidanceMaxCandidates must be non-negative" }
        require(lbTreeBudget >= 0L) { "lbTreeBudget must be non-negative" }
        require(rootCrashWorkLimit >= 1L) { "rootCrashWorkLimit must be positive" }
        require(directionalHistoryMaxDepth >= 0) { "directionalHistoryMaxDepth must be non-negative" }
        require(checkedHistoryWorkShare >= 1L) { "checkedHistoryWorkShare must be positive" }
        require(checkedHistoryMinWork >= 0L) { "checkedHistoryMinWork must be non-negative" }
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

// Optional `--tune backtrack.*` overrides for low-level BacktrackParams inprocessing, probing, learned-store cleanup,
// batch sizing, and arithmetic-learning micro-knobs. Null leaves each arm's configured value intact.
@Suppress("LongParameterList")
internal data class BacktrackParamOverrides(
    val learnedMemoryWork: Long? = null,
    val learnedMemoryScratchBytes: Long? = null,
    val vivifyBatch: Int? = null,
    val subsumeBatch: Int? = null,
    val inprocessingCadence: Int? = null,
    val rootSimplifyBatch: Int? = null,
    val rootProbeBatch: Int? = null,
    val rootProbeImplications: Boolean? = null,
    val rootProbeBinaryGate: Boolean? = null,
    val rootProbeGeneralGate: Boolean? = null,
    val rootProbeWork: Long? = null,
    val inprocessingWork: Long? = null,
    val inprocessingRootWork: Long? = null,
    val inprocessingProbeWork: Long? = null,
    val inprocessingProbeInterval: Long? = null,
    val inprocessingSubsumeWork: Long? = null,
    val inprocessingVivifyWork: Long? = null,
    val inprocessingInterval: Long? = null,
    val inprocessingGrowth: Int? = null,
    val inprocessingCooldown: Long? = null,
    val inprocessingWarmupWork: Long? = null,
    val arithmeticLearningWork: Long? = null,
    val arithmeticLearningAllocationBytes: Long? = null,
) {
    val isEmpty: Boolean get() = this == NONE

    fun applyTo(params: BacktrackParams): BacktrackParams {
        if (isEmpty) return params
        return params.copy(
            learnedMemoryWork = learnedMemoryWork ?: params.learnedMemoryWork,
            learnedMemoryScratchBytes = learnedMemoryScratchBytes ?: params.learnedMemoryScratchBytes,
            vivifyBatch = vivifyBatch ?: params.vivifyBatch,
            subsumeBatch = subsumeBatch ?: params.subsumeBatch,
            inprocessingCadence = inprocessingCadence ?: params.inprocessingCadence,
            rootSimplifyBatch = rootSimplifyBatch ?: params.rootSimplifyBatch,
            rootProbeBatch = rootProbeBatch ?: params.rootProbeBatch,
            rootProbeImplications = rootProbeImplications ?: params.rootProbeImplications,
            rootProbeBinaryGate = rootProbeBinaryGate ?: params.rootProbeBinaryGate,
            rootProbeGeneralGate = rootProbeGeneralGate ?: params.rootProbeGeneralGate,
            rootProbeWork = rootProbeWork ?: params.rootProbeWork,
            inprocessingWork = inprocessingWork ?: params.inprocessingWork,
            inprocessingRootWork = inprocessingRootWork ?: params.inprocessingRootWork,
            inprocessingProbeWork = inprocessingProbeWork ?: params.inprocessingProbeWork,
            inprocessingProbeInterval = inprocessingProbeInterval ?: params.inprocessingProbeInterval,
            inprocessingSubsumeWork = inprocessingSubsumeWork ?: params.inprocessingSubsumeWork,
            inprocessingVivifyWork = inprocessingVivifyWork ?: params.inprocessingVivifyWork,
            inprocessingInterval = inprocessingInterval ?: params.inprocessingInterval,
            inprocessingGrowth = inprocessingGrowth ?: params.inprocessingGrowth,
            inprocessingCooldown = inprocessingCooldown ?: params.inprocessingCooldown,
            inprocessingWarmupWork = inprocessingWarmupWork ?: params.inprocessingWarmupWork,
            arithmeticLearningWork = arithmeticLearningWork ?: params.arithmeticLearningWork,
            arithmeticLearningAllocationBytes = arithmeticLearningAllocationBytes
                ?: params.arithmeticLearningAllocationBytes,
        )
    }

    companion object {
        val NONE = BacktrackParamOverrides()
    }
}
