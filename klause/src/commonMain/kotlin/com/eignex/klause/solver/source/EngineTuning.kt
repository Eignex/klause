package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.MAX_DUAL_SCALE_BITS
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.portfolio.PortfolioTuning
import com.eignex.klause.presolve.PresolveTuning

// Reflection-free KMP parser and registry for internal `--tune <engine>.<key>=<value>` overrides.
// Parses once at plan construction via `.copy(...)` and stays hidden from the public `ExecutionOption` surface.
internal class TuningField<T>(
    val key: String,
    val edit: (engine: String, rawValue: String) -> (T) -> T,
)

// Sets one field to a parsed value. Edits of the same field to the same value are equal, so a tuning struct that
// carries edits still compares by content.
private data class TuningEdit<T, V>(val value: V, val update: (T, V) -> T) : (T) -> T {
    override fun invoke(current: T): T = update(current, value)
}

internal class TuningSchema<T>(
    val engine: String,
    fields: List<TuningField<T>>,
) {
    private val byKey: Map<String, TuningField<T>> = LinkedHashMap<String, TuningField<T>>(fields.size * 2).apply {
        for (field in fields) {
            check(put(field.key, field) == null) { "duplicate tuning schema key `$engine.${field.key}`" }
        }
    }

    val keys: Set<String> get() = byKey.keys

    fun apply(current: T, key: String, rawValue: String): T {
        val field = byKey[key] ?: pipelineConfigError(
            "unknown tuning key `$engine.$key`; valid keys for `$engine`: ${byKey.keys.sorted().joinToString()}",
        )
        return field.edit(engine, rawValue)(current)
    }
}

// The fields of a tuning struct that `T` holds, as fields of `T`.
private fun <T, P> List<TuningField<P>>.within(read: (T) -> P, write: (T, P) -> T): List<TuningField<T>> =
    map { field ->
        TuningField<T>(field.key) { engine, raw ->
            val edit = field.edit(engine, raw)
            return@TuningField { t -> write(t, edit(read(t))) }
        }
    }

private typealias ValueParser<V> = (String, String) -> V

private fun <T, V> field(key: String, parse: ValueParser<V>, update: T.(V) -> T): TuningField<T> =
    TuningField(key) { engine, raw -> TuningEdit(parse("$engine.$key", raw), update) }

private fun <N : Comparable<N>> integer(range: ClosedRange<N>, parse: (String) -> N?): ValueParser<N> = { key, raw ->
    val value = parse(raw) ?: pipelineConfigError("tuning `$key` expects an integer, got `$raw`")
    if (value !in range) {
        pipelineConfigError(
            "tuning `$key` expects an integer in [${range.start}, ${range.endInclusive}], got `$value`",
        )
    }
    value
}

private fun intIn(range: IntRange) = integer(range, String::toIntOrNull)
private fun longIn(range: LongRange) = integer(range, String::toLongOrNull)
private val nonNegativeInt = intIn(0..Int.MAX_VALUE)
private val positiveInt = intIn(1..Int.MAX_VALUE)
private val nonNegativeLong = longIn(0L..Long.MAX_VALUE)
private val positiveLong = longIn(1L..Long.MAX_VALUE)

private fun finiteDouble(
    min: Double = 0.0,
    max: Double = Double.POSITIVE_INFINITY,
    minInclusive: Boolean = true,
    maxInclusive: Boolean = true,
): ValueParser<Double> = { key, raw ->
    val parsed = raw.toDoubleOrNull()?.takeIf(Double::isFinite)
        ?: pipelineConfigError("tuning `$key` expects a finite number, got `$raw`")
    val value = if (parsed == 0.0) 0.0 else parsed
    val lowOk = if (minInclusive) value >= min else value > min
    val highOk = if (maxInclusive) value <= max else value < max
    if (!lowOk || !highOk) {
        val lo = if (minInclusive) "[" else "("
        val hi = if (maxInclusive) "]" else ")"
        pipelineConfigError("tuning `$key` expects a finite number in $lo$min, $max$hi, got `$raw`")
    }
    value
}

private val nonNegativeDouble = finiteDouble()
private val positiveDouble = finiteDouble(minInclusive = false)
private val fraction = finiteDouble(max = 1.0)
private val positiveFraction = finiteDouble(max = 1.0, minInclusive = false)
private val booleanValue: ValueParser<Boolean> = { key, raw ->
    raw.toBooleanStrictOrNull() ?: pipelineConfigError("tuning `$key` expects true|false, got `$raw`")
}

internal val BNB_TUNING_SCHEMA: TuningSchema<BnbTuning> = TuningSchema(
    engine = "bnb",
    fields = listOf(
        field("rounding-heuristic-full-depth", nonNegativeInt) { copy(roundingHeuristicFullDepth = it) },
        field("rounding-heuristic-cadence", positiveLong) { copy(roundingHeuristicCadence = it) },
        field("node-lp-compact-retired-rows", positiveInt) { copy(nodeLpCompactRetiredRows = it) },
        field("probe-side-node-iteration-factor", positiveInt) { copy(probeSideNodeIterationFactor = it) },
        field("probe-min-iterations-per-side", positiveInt) { copy(probeMinIterationsPerSide = it) },
        field("probe-node-budget-divisor", positiveInt) { copy(probeNodeBudgetDivisor = it) },
        field("spatial-node-lp-pivot-factor", nonNegativeInt) { copy(spatialNodeLpPivotFactor = it) },
        field("spatial-node-lp-pivot-base", nonNegativeInt) { copy(spatialNodeLpPivotBase = it) },
        field("spatial-node-lp-max-restarts", nonNegativeInt) { copy(spatialNodeLpMaxRestarts = it) },
        field("spatial-max-lp-bits", positiveInt) { copy(spatialMaxLpBits = it) },
        field("spatial-exact-rounding-bits", intIn(1..62)) { copy(spatialExactRoundingBits = it) },
        field("spatial-max-propagation-steps", positiveInt) { copy(spatialMaxPropagationSteps = it) },
        field("spatial-max-exact-propagation-steps", positiveInt) { copy(spatialMaxExactPropagationSteps = it) },
        field("spatial-min-improvement", nonNegativeDouble) { copy(spatialMinImprovement = it) },
        field("polish-max-rounds", nonNegativeInt) { copy(polishMaxRounds = it) },
        field("polish-max-iterations", nonNegativeInt) { copy(polishMaxIterations = it) },
        field("polish-required-decrease", positiveFraction) { copy(polishRequiredDecrease = it) },
        field("max-guard-coefficient", positiveLong) { copy(maxGuardCoefficient = it) },
        field("frontier-refutation-max-entries", positiveInt) { copy(frontierRefutationMaxEntries = it) },
        field("frontier-refutation-work-divisor", positiveLong) { copy(frontierRefutationWorkDivisor = it) },
        field("compact-refutation-max-depth", positiveInt) { copy(compactRefutationMaxDepth = it) },
        field("compact-refutation-max-visited", positiveInt) { copy(compactRefutationMaxVisited = it) },
    ),
)

internal val PRESOLVE_TUNING_SCHEMA: TuningSchema<PresolveTuning> = TuningSchema(
    engine = "presolve",
    fields = listOf(
        field("max-presolve-rounds", nonNegativeInt) { copy(maxPresolveRounds = it) },
        field("abort-fraction", fraction) { copy(abortFraction = it) },
        field("rerun-change-fraction", fraction) { copy(rerunChangeFraction = it) },
        field("max-pass-slice-divisor", positiveInt) { copy(maxPassSliceDivisor = it) },
        field("max-non-shrinking-rounds", positiveInt) { copy(maxNonShrinkingRounds = it) },
        field("fast-pass-cooldown-divisor", positiveInt) { copy(fastPassCooldownDivisor = it) },
        field("max-presolve-harvest-rounds", nonNegativeInt) { copy(maxPresolveHarvestRounds = it) },
        field("pre-probing-lp-budget-divisor", positiveLong) { copy(preProbingLpBudgetDivisor = it) },
        field("max-fruitless-pre-bake-columns", positiveInt) { copy(maxFruitlessPreBakeColumns = it) },
        field("underdetermined-ratio", positiveInt) { copy(underdeterminedRatio = it) },
        field("occurrence-eager-remove-limit", nonNegativeInt) { copy(occurrenceEagerRemoveLimit = it) },
        field("domain-carve-span-cap", nonNegativeLong) { copy(domainCarveSpanCap = it) },
        field("probe-per-var", nonNegativeInt) { copy(probeBudgetPerVar = it) },
        field("probe-total", nonNegativeInt) { copy(probeTotalBudget = it) },
        field("integer-probe-initial-credit", nonNegativeInt) { copy(integerProbeInitialCredit = it) },
        field("integer-probe-credit-per-refutation", nonNegativeInt) { copy(integerProbeCreditPerRefutation = it) },
        field("integer-probe-budget-divisor", positiveLong) { copy(integerProbeBudgetDivisor = it) },
        field("probe-source-visits-per-row", positiveLong) { copy(probeSourceVisitsPerRow = it) },
        field("affine-wide-fill-in", nonNegativeInt) { copy(affineWideFillIn = it) },
        field("fold-absorb-cap", nonNegativeInt) { copy(foldAbsorbCap = it) },
        field("sub-sum-max-scale", positiveLong) { copy(subSumMaxScale = it) },
        field("max-expanded-bins", nonNegativeInt) { copy(maxExpandedBins = it) },
        field("compact-expansion-table-cap", nonNegativeLong) { copy(compactExpansionTableCap = it) },
    ),
)

internal val LOCALSEARCH_TUNING_SCHEMA: TuningSchema<LocalSearchTuning> = TuningSchema(
    engine = "localsearch",
    fields = listOf(
        field("implied-factor-initial-weight", positiveDouble) { copy(impliedFactorInitialWeight = it) },
        field("schedule-window", positiveLong) { copy(scheduleWindow = it) },
        field("wide-domain-draws", positiveInt) { copy(wideDomainDraws = it) },
        field("anchored-draw-bits", intIn(0..61)) { copy(anchoredDrawBits = it) },
        field("scored-objective-max-batch", positiveInt) { copy(scoredObjectiveMaxBatch = it) },
        field("repair-max-depth", nonNegativeInt) { copy(repairMaxDepth = it) },
        field("repair-max-alternatives", positiveInt) { copy(repairMaxAlternatives = it) },
        field("repair-max-choice-values", positiveLong) { copy(repairMaxChoiceValues = it) },
        field("real-refresh-interval", positiveInt) { copy(realRefreshInterval = it) },
        field("real-equation-newton-rounds", nonNegativeInt) { copy(realEquationNewtonRounds = it) },
        field("real-move-open-reach", positiveDouble) { copy(realMoveOpenReach = it) },
        field("real-move-step-ratio", finiteDouble(min = 1.0, minInclusive = false)) { copy(realMoveStepRatio = it) },
        field("argmin-max-satisfied-breakpoints", nonNegativeInt) { copy(argminMaxSatisfiedBreakpoints = it) },
        field("argmin-fallback-random-tries", nonNegativeInt) { copy(argminFallbackRandomTries = it) },
        field("greedy-init-max-tries", positiveInt) { copy(greedyInitMaxTries = it) },
        field("objective-seed-max-step", positiveInt) { copy(objectiveSeedMaxStep = it) },
        field("stall-swap-attempts-per-swap", positiveInt) { copy(stallSwapAttemptsPerSwap = it) },
        field("partition-relocation-proposals", nonNegativeInt) { copy(partitionRelocationProposals = it) },
        field("partition-relocation-attempts", nonNegativeInt) { copy(partitionRelocationAttempts = it) },
    ),
)

internal val BACKTRACK_PARAM_FIELDS = listOf<TuningField<BacktrackParams>>(
    field("learned-memory-work", nonNegativeLong) { copy(learnedMemoryWork = it) },
    field("learned-memory-scratch-bytes", nonNegativeLong) { copy(learnedMemoryScratchBytes = it) },
    field("vivify-batch", positiveInt) { copy(vivifyBatch = it) },
    field("subsume-batch", positiveInt) { copy(subsumeBatch = it) },
    field("inprocessing-cadence", positiveInt) { copy(inprocessingCadence = it) },
    field("root-simplify-batch", positiveInt) { copy(rootSimplifyBatch = it) },
    field("root-probe-batch", nonNegativeInt) { copy(rootProbeBatch = it) },
    field("root-probe-implications", booleanValue) { copy(rootProbeImplications = it) },
    field("root-probe-binary-gate", booleanValue) { copy(rootProbeBinaryGate = it) },
    field("root-probe-general-gate", booleanValue) { copy(rootProbeGeneralGate = it) },
    field("root-probe-work", positiveLong) { copy(rootProbeWork = it) },
    field("inprocessing-work", nonNegativeLong) { copy(inprocessingWork = it) },
    field("inprocessing-root-work", nonNegativeLong) { copy(inprocessingRootWork = it) },
    field("inprocessing-probe-work", nonNegativeLong) { copy(inprocessingProbeWork = it) },
    field("inprocessing-probe-interval", nonNegativeLong) { copy(inprocessingProbeInterval = it) },
    field("inprocessing-subsume-work", nonNegativeLong) { copy(inprocessingSubsumeWork = it) },
    field("inprocessing-vivify-work", nonNegativeLong) { copy(inprocessingVivifyWork = it) },
    field("inprocessing-interval", nonNegativeLong) { copy(inprocessingInterval = it) },
    field("inprocessing-growth", nonNegativeInt) { copy(inprocessingGrowth = it) },
    field("inprocessing-cooldown", nonNegativeLong) { copy(inprocessingCooldown = it) },
    field("inprocessing-warmup-work", nonNegativeLong) { copy(inprocessingWarmupWork = it) },
    field("arithmetic-learning-work", nonNegativeLong) { copy(arithmeticLearningWork = it) },
    field("arithmetic-learning-allocation-bytes", nonNegativeLong) { copy(arithmeticLearningAllocationBytes = it) },
)

internal val BACKTRACK_TUNING_SCHEMA: TuningSchema<BacktrackTuning> = TuningSchema(
    engine = "backtrack",
    fields = listOf<TuningField<BacktrackTuning>>(
        field("learned-cap-admission-divisor", positiveInt) { copy(learnedCapAdmissionDivisor = it) },
        field("learned-reduction-interval", positiveLong) { copy(learnedReductionInterval = it) },
        field("learned-idle-retired-per-mille", intIn(0..1000)) { copy(learnedIdleRetiredPerMille = it) },
        field("probe-neighborhood-clauses", nonNegativeInt) { copy(probeNeighborhoodClauses = it) },
        field("probe-neighborhood-literals", nonNegativeInt) { copy(probeNeighborhoodLiterals = it) },
        field("root-literal-limit", positiveInt) { copy(rootLiteralLimit = it) },
        field("probe-implication-limit", nonNegativeInt) { copy(probeImplicationLimit = it) },
        field("subsumption-index-clauses", positiveInt) { copy(subsumptionIndexClauses = it) },
        field("parity-work-cap", nonNegativeLong) { copy(parityWorkCap = it) },
        field("parity-max-bytes", nonNegativeLong) { copy(parityMaxBytes = it) },
        field("parity-max-learned-binary-scan", nonNegativeInt) { copy(parityMaxLearnedBinaryScan = it) },
        field("lp-verify-work-divisor", positiveLong) { copy(lpVerifyWorkDivisor = it) },
        field("clause-primal-initial-work", nonNegativeLong) { copy(clausePrimalInitialWork = it) },
        field("clause-primal-work-divisor", positiveLong) { copy(clausePrimalWorkDivisor = it) },
        field("lp-guidance-max-candidates", nonNegativeInt) { copy(lpGuidanceMaxCandidates = it) },
        field("directional-history-max-depth", nonNegativeInt) { copy(directionalHistoryMaxDepth = it) },
        field("checked-history-work-share", positiveLong) { copy(checkedHistoryWorkShare = it) },
        field("checked-history-min-work", nonNegativeLong) { copy(checkedHistoryMinWork = it) },
        field("pump-rounds", nonNegativeInt) { copy(pumpRounds = it) },
        field("pump-max-restarts", nonNegativeInt) { copy(pumpMaxRestarts = it) },
        field("pump-min-flip", positiveInt) { copy(pumpMinFlip = it) },
        field("pump-assembly-max-storage-units", nonNegativeLong) { copy(pumpAssemblyMaxStorageUnits = it) },
        field("pump-component-storage-bytes", nonNegativeLong) { copy(pumpComponentStorageBytes = it) },
    ) + BACKTRACK_PARAM_FIELDS.map { field ->
        TuningField<BacktrackTuning>(field.key) { engine, raw ->
            val edit = field.edit(engine, raw)
            return@TuningField { t -> t.copy(paramEdits = t.paramEdits + (field.key to edit)) }
        }
    },
)

internal val PORTFOLIO_TUNING_SCHEMA: TuningSchema<PortfolioTuning> = TuningSchema(
    engine = "portfolio",
    fields = listOf(
        field("slice-work", positiveLong) { copy(sliceWork = it) },
        field("slice-max-work", positiveLong) { copy(maxSliceWork = it, explicitMaxSliceWork = true) },
        field("slice-growth", finiteDouble(min = 1.0)) { copy(sliceGrowth = it) },
        field("phase-retention", fraction) { copy(phaseRetention = it) },
        field("reseed-stale-threshold", nonNegativeInt) { copy(reseedStaleThreshold = it) },
        field("companion-active-ms", longIn(1L..60_000L)) { copy(companionActiveMillis = it) },
    ),
)

private val LP_ENGINE_FIELDS = listOf<TuningField<LpEngineTuning>>(
    field("default-refactor-update-limit", positiveInt) { copy(defaultRefactorUpdateLimit = it) },
    field("refactor-relative-residual-tolerance", positiveDouble) { copy(refactorRelativeResidualTolerance = it) },
    field("bland-stall-base", nonNegativeInt) { copy(blandStallBase = it) },
    field("primal-refresh-interval", positiveInt) { copy(primalRefreshInterval = it) },
    field("dual-stall-threshold", positiveInt) { copy(dualStallThreshold = it) },
    field("dual-stall-max-threshold", positiveInt) { copy(dualStallMaxThreshold = it) },
    field("dual-stall-relief", nonNegativeInt) { copy(dualStallRelief = it) },
    field("theory-sample-limit", positiveInt) { copy(theorySampleLimit = it) },
    field("devex-weight-threshold", positiveFraction) { copy(devexWeightThreshold = it) },
    field("dse-min-weight", positiveDouble) { copy(dseMinWeight = it) },
    field("dse-min-adaptive-rows", positiveInt) { copy(dseMinAdaptiveRows = it) },
    field("dse-max-density", positiveFraction) { copy(dseMaxDensity = it) },
    field("dse-dense-switch-count", positiveInt) { copy(dseDenseSwitchCount = it) },
    field("min-indexed-leaving-rows", positiveInt) { copy(minIndexedLeavingRows = it) },
    field("dual-pivot-row-dense-ratio", positiveDouble) { copy(dualPivotRowDenseRatio = it) },
    field("min-crash-pivot-ratio", positiveFraction) { copy(minCrashPivotRatio = it) },
    field(
        "artificial-bound-factor",
        finiteDouble(min = 1.0, minInclusive = false),
    ) { copy(artificialBoundFactor = it) },
    field("artificial-bound-floor", positiveDouble) { copy(artificialBoundFloor = it) },
    field("artificial-bound-ceiling", positiveDouble) { copy(artificialBoundCeiling = it) },
    field("perturbation-max-rounds", nonNegativeInt) { copy(perturbationMaxRounds = it) },
    field("perturbation-base-scale", positiveDouble) { copy(perturbationBaseScale = it) },
    field("perturbation-max-heal-ratio", positiveDouble) { copy(perturbationMaxHealRatio = it) },
    field("exact-dual-budget-fraction", positiveFraction) { copy(exactDualBudgetFraction = it) },
    field("cleanup-pivots", nonNegativeInt) { copy(cleanupPivots = it) },
    field("exact-dual-first-attempt-bits", positiveInt) { copy(exactDualFirstAttemptBits = it) },
    field("exact-dual-precision-margin", nonNegativeInt) { copy(exactDualPrecisionMargin = it) },
    field("exact-dual-min-gain-bits", positiveInt) { copy(exactDualMinGainBits = it) },
    field("exact-dual-stall-steps", positiveInt) { copy(exactDualStallSteps = it) },
    field("reconstruction-max-denominator", positiveLong) { copy(reconstructionMaxDenominator = it) },
    field("reconstruction-floor-bits", intIn(1..60)) { copy(reconstructionFloorBits = it) },
    field("open-pivot-max-cells", nonNegativeInt) { copy(openPivotMaxCells = it) },
    field("max-point-repairs", nonNegativeInt) { copy(maxPointRepairs = it) },
    field("max-point-repair-candidates", nonNegativeInt) { copy(maxPointRepairCandidates = it) },
    field("sparse-point-recovery-min-rows", nonNegativeInt) { copy(sparsePointRecoveryMinRows = it) },
    field("default-dual-scale-bits", intIn(0..MAX_DUAL_SCALE_BITS)) { copy(defaultDualScaleBits = it) },
    field("max-exact-farkas-folds", nonNegativeInt) { copy(maxExactFarkasFolds = it) },
    field("tableau-min-violation", positiveDouble) { copy(tableauMinViolation = it) },
    field("max-tableau-cut-divisors", nonNegativeInt) { copy(maxTableauCutDivisors = it) },
    field("max-component-deduction-cache-bytes", nonNegativeLong) { copy(maxComponentDeductionCacheBytes = it) },
    field("max-unadmitted-component-owners", positiveInt) { copy(maxUnadmittedComponentOwners = it) },
)

private val LP_BOUNDING_FIELDS = listOf<TuningField<LpBoundingTuning>>(
    field("ladder-warmup", positiveInt) { copy(ladderWarmup = it) },
    field("ladder-window", positiveInt) { copy(ladderWindow = it) },
    field("ladder-reprobe-base", positiveInt) { copy(ladderReprobeBase = it) },
    field("ladder-reprobe-max", positiveInt) { copy(ladderReprobeMax = it) },
    field("ladder-cut-cost-weight", positiveInt) { copy(ladderCutCostWeight = it) },
    field("min-node-work-ops", positiveLong) { copy(minNodeWorkOps = it) },
    field("max-node-work-ops", positiveLong) { copy(maxNodeWorkOps = it) },
    field("initial-node-work-ops", positiveLong) { copy(initialNodeWorkOps = it) },
    field("size-budget-extent-factor", positiveLong) { copy(sizeBudgetExtentFactor = it) },
    field("work-budget-degenerate-share", fraction) { copy(workBudgetDegenerateShare = it) },
    field("work-budget-shrink-scale", positiveInt) { copy(workBudgetShrinkScale = it) },
    field("gated-update-limit", positiveInt) { copy(gatedUpdateLimit = it) },
    field("root-primal-guidance-bytes", nonNegativeLong) { copy(rootPrimalGuidanceBytes = it) },
    field("root-progress-check-work", nonNegativeLong) { copy(rootProgressCheckWork = it) },
    field("root-rounding-unproductive-work-divisor", positiveLong) { copy(rootRoundingUnproductiveWorkDivisor = it) },
    field("gomory-cuts-per-round", nonNegativeInt) { copy(gomoryCutsPerRound = it) },
    field("search-cut-rounds", nonNegativeInt) { copy(searchCutRounds = it) },
    field("min-row-generation-batch", positiveInt) { copy(minRowGenerationBatch = it) },
    field("lp-nogood-pool-default-cap", nonNegativeInt) { copy(lpNogoodPoolDefaultCap = it) },
    field("shave-max-iters", nonNegativeInt) { copy(shaveMaxIters = it) },
    field("obbt-max-vars", nonNegativeInt) { copy(obbtMaxVars = it) },
    field("lp-harvest-max-relaxation-cost", nonNegativeLong) { copy(lpHarvestMaxRelaxationCost = it) },
    field("min-component-cells", nonNegativeLong) { copy(minComponentCells = it) },
    field("max-component-bytes", nonNegativeLong) { copy(maxComponentBytes = it) },
    field("max-reuse-components", nonNegativeInt) { copy(maxReuseComponents = it) },
    field("max-component-preparation-work", nonNegativeLong) { copy(maxComponentPreparationWork = it) },
    field("component-ladder-window", positiveInt) { copy(componentLadderWindow = it) },
    field("component-checks-per-offer", positiveInt) { copy(componentChecksPerOffer = it) },
    field("component-restoration-work-per-check", nonNegativeLong) { copy(componentRestorationWorkPerCheck = it) },
    field("component-refutation-margin", nonNegativeLong) { copy(componentRefutationMargin = it) },
    field("max-proof-components", nonNegativeInt) { copy(maxProofComponents = it) },
    field("max-proof-dimension", nonNegativeInt) { copy(maxProofDimension = it) },
)

private val LP_CUT_FIELDS = listOf<TuningField<CutTuning>>(
    field("cut-pool-max-cuts", nonNegativeInt) { copy(cutPoolMaxCuts = it) },
    field("cut-pool-max-preparation-units", nonNegativeLong) { copy(cutPoolMaxPreparationUnits = it) },
    field("cut-pool-min-orthogonality", fraction) { copy(cutPoolMinOrthogonality = it) },
    field("cut-activity-decay", positiveFraction) { copy(cutActivityDecay = it) },
    field("cut-pool-max-consecutive-inactive", positiveInt) { copy(cutPoolMaxConsecutiveInactive = it) },
    field("max-aggregation-rows", nonNegativeInt) { copy(maxAggregationRows = it) },
    field("max-aggregation-cuts", nonNegativeInt) { copy(maxAggregationCuts = it) },
    field("max-assignment-values", nonNegativeInt) { copy(maxAssignmentValues = it) },
    field("max-circuit-cuts", nonNegativeInt) { copy(maxCircuitCuts = it) },
    field("max-gcc-vars", nonNegativeInt) { copy(maxGccVars = it) },
    field("max-gcc-values", nonNegativeInt) { copy(maxGccValues = it) },
    field("max-implied-bound-candidates", nonNegativeInt) { copy(maxImpliedBoundCandidates = it) },
    field("max-cover-lift-capacity", nonNegativeLong) { copy(maxCoverLiftCapacity = it) },
    field("model-cut-max-mir-rows", nonNegativeInt) { copy(modelCutMaxMirRows = it) },
    field("model-cut-max-row-width", nonNegativeInt) { copy(modelCutMaxRowWidth = it) },
    field("model-cut-max-pair-rows", nonNegativeInt) { copy(modelCutMaxPairRows = it) },
    field("model-cut-max-divisors-per-row", nonNegativeInt) { copy(modelCutMaxDivisorsPerRow = it) },
    field("model-cut-max-candidates", nonNegativeInt) { copy(modelCutMaxCandidates = it) },
    field("model-cut-max-cuts", nonNegativeInt) { copy(modelCutMaxCuts = it) },
    field("model-cut-max-int-coeff", positiveLong) { copy(modelCutMaxIntCoeff = it) },
    field("model-cut-max-int-rhs", positiveLong) { copy(modelCutMaxIntRhs = it) },
    field("model-cut-max-exact-bits", positiveInt) { copy(modelCutMaxExactBits = it) },
    field("default-root-cut-rounds", nonNegativeInt) { copy(defaultRootCutRounds = it) },
    field("max-root-cuts-per-round", nonNegativeInt) { copy(maxRootCutsPerRound = it) },
    field("max-root-cuts", nonNegativeInt) { copy(maxRootCuts = it) },
    field("root-cut-work-limit", nonNegativeLong) { copy(rootCutWorkLimit = it) },
    field("min-cut-efficacy", nonNegativeDouble) { copy(minCutEfficacy = it) },
    field("cut-tailing-off-relative", nonNegativeDouble) { copy(cutTailingOffRelative = it) },
    field(
        "model-cut-min-fractional-part",
        finiteDouble(max = 0.5, minInclusive = false, maxInclusive = false),
    ) { copy(modelCutMinFractionalPart = it) },
    field("scheduling-completion-min-gap", nonNegativeDouble) { copy(schedulingCompletionMinGap = it) },
)

private val LP_RELAXATION_FIELDS = listOf<TuningField<LpRelaxationTuning>>(
    field("hull-compact-max-columns", nonNegativeInt) { copy(hullCompactMaxColumns = it) },
    field("hull-expanded-max-columns", nonNegativeInt) { copy(hullExpandedMaxColumns = it) },
    field("max-rlt-row", nonNegativeInt) { copy(maxRltRow = it) },
    field("max-rlt-columns", nonNegativeInt) { copy(maxRltColumns = it) },
    field("max-ti-horizon", nonNegativeInt) { copy(maxTiHorizon = it) },
    field("max-cumulative-row-tasks", nonNegativeInt) { copy(maxCumulativeRowTasks = it) },
    field("min-makespan-cover", positiveInt) { copy(minMakespanCover = it) },
    field("max-makespan-vars", nonNegativeInt) { copy(maxMakespanVars = it) },
    field("makespan-link-rounds", nonNegativeLong) { copy(makespanLinkRounds = it) },
)

internal val LP_TUNING_SCHEMA: TuningSchema<LpTuning> = TuningSchema(
    engine = "lp",
    fields = listOf<TuningField<LpTuning>>(
        field("obbt-max-lp-rows", nonNegativeInt) { copy(obbtMaxLpRows = it) },
        field("obbt-neighborhood-rows", positiveInt) { copy(obbtNeighborhoodRows = it) },
        field("fbbt-max-passes", nonNegativeInt) { copy(fbbtMaxPasses = it) },
        field("max-refutation-rounds", nonNegativeInt) { copy(maxRefutationRounds = it) },
        field("max-refutation-eliminations", nonNegativeInt) { copy(maxRefutationEliminations = it) },
        field("max-refutation-row-terms", positiveInt) { copy(maxRefutationRowTerms = it) },
        field("source-lp-work-quantum", positiveLong) { copy(sourceLpWorkQuantum = it) },
        field("source-lp-operations", nonNegativeInt) { copy(sourceLpMaxOperations = it) },
    ) + LP_ENGINE_FIELDS.within(LpTuning::engine) { t, v -> t.copy(engine = v) } +
        LP_BOUNDING_FIELDS.within(LpTuning::bounding) { t, v -> t.copy(bounding = v) } +
        LP_CUT_FIELDS.within(LpTuning::cut) { t, v -> t.copy(cut = v) } +
        LP_RELAXATION_FIELDS.within(LpTuning::relaxation) { t, v -> t.copy(relaxation = v) },
)

// Immutable bundle of per-engine tuning structs parsed once from internal `--tune` overrides.
internal data class EngineTuning(
    val bnb: BnbTuning = BnbTuning.DEFAULT,
    val presolve: PresolveTuning = PresolveTuning.DEFAULT,
    val localSearch: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    val backtrack: BacktrackTuning = BacktrackTuning.DEFAULT,
    val lp: LpTuning = LpTuning.DEFAULT,
    val portfolio: PortfolioTuning = PortfolioTuning.DEFAULT,
) {
    val lpEngine: LpEngineTuning get() = lp.engine

    val isDefault: Boolean get() = this == DEFAULT

    companion object {
        val DEFAULT: EngineTuning = EngineTuning()

        // Applies one `key=value` override of an engine to its struct in the bundle.
        private val sections: Map<String, (EngineTuning, String, String) -> EngineTuning> = mapOf(
            section(BNB_TUNING_SCHEMA, EngineTuning::bnb) { t, v -> t.copy(bnb = v) },
            section(PRESOLVE_TUNING_SCHEMA, EngineTuning::presolve) { t, v -> t.copy(presolve = v) },
            section(LOCALSEARCH_TUNING_SCHEMA, EngineTuning::localSearch) { t, v -> t.copy(localSearch = v) },
            section(BACKTRACK_TUNING_SCHEMA, EngineTuning::backtrack) { t, v -> t.copy(backtrack = v) },
            section(LP_TUNING_SCHEMA, EngineTuning::lp) { t, v -> t.copy(lp = v) },
            section(PORTFOLIO_TUNING_SCHEMA, EngineTuning::portfolio) { t, v -> t.copy(portfolio = v) },
        )

        private fun <T> section(
            schema: TuningSchema<T>,
            read: (EngineTuning) -> T,
            write: (EngineTuning, T) -> EngineTuning,
        ): Pair<String, (EngineTuning, String, String) -> EngineTuning> =
            schema.engine to { tuning, key, raw -> write(tuning, schema.apply(read(tuning), key, raw)) }

        fun parse(overrides: List<String>): EngineTuning {
            if (overrides.isEmpty()) return DEFAULT
            val seen = HashSet<String>(overrides.size * 2)
            var tuning = DEFAULT
            for (raw in overrides) {
                val eq = raw.indexOf('=')
                if (eq <= 0 || eq == raw.lastIndex) {
                    pipelineConfigError("malformed tuning override `$raw`; expected <engine>.<key>=<value>")
                }
                val lhs = raw.substring(0, eq)
                val value = raw.substring(eq + 1)
                if (lhs.any(Char::isWhitespace) || value.any(Char::isWhitespace)) {
                    pipelineConfigError("malformed tuning override `$raw`; whitespace is not allowed")
                }
                val dot = lhs.indexOf('.')
                if (dot <= 0 || dot == lhs.lastIndex || lhs.indexOf('.', dot + 1) >= 0) {
                    pipelineConfigError("malformed tuning key `$lhs`; expected <engine>.<key>")
                }
                val engine = lhs.substring(0, dot)
                val key = lhs.substring(dot + 1)
                if (!seen.add(lhs)) {
                    pipelineConfigError("duplicate tuning override `$lhs`")
                }
                val update = sections[engine] ?: pipelineConfigError(
                    "unknown tuning engine `$engine`; valid engines: ${sections.keys.sorted().joinToString()}",
                )
                tuning = update(tuning, key, value)
            }
            tuning.validate()
            return tuning
        }

        private fun <N : Comparable<N>> atLeast(key: String, value: N, lowerKey: String, lower: N) {
            if (value < lower) pipelineConfigError("tuning `$key` ($value) must be >= `$lowerKey` ($lower)")
        }

        private fun EngineTuning.validate() {
            atLeast(
                "lp.artificial-bound-ceiling", lp.engine.artificialBoundCeiling,
                "lp.artificial-bound-floor", lp.engine.artificialBoundFloor,
            )
            val bounds = lp.bounding
            atLeast("lp.max-node-work-ops", bounds.maxNodeWorkOps, "lp.min-node-work-ops", bounds.minNodeWorkOps)
            if (bounds.initialNodeWorkOps !in bounds.minNodeWorkOps..bounds.maxNodeWorkOps) {
                pipelineConfigError(
                    "tuning `lp.initial-node-work-ops` (${bounds.initialNodeWorkOps}) must be in " +
                        "[${bounds.minNodeWorkOps}, ${bounds.maxNodeWorkOps}]",
                )
            }
            atLeast(
                "lp.ladder-reprobe-max", bounds.ladderReprobeMax, "lp.ladder-reprobe-base", bounds.ladderReprobeBase,
            )
            if (lp.cut.maxRootCutsPerRound > lp.cut.maxRootCuts) {
                pipelineConfigError(
                    "tuning `lp.max-root-cuts-per-round` (${lp.cut.maxRootCutsPerRound}) must be <= " +
                        "`lp.max-root-cuts` (${lp.cut.maxRootCuts})",
                )
            }
            atLeast("portfolio.slice-max-work", portfolio.maxSliceWork, "portfolio.slice-work", portfolio.sliceWork)
        }
    }
}
