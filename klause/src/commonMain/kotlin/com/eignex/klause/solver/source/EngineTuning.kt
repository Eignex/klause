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
    private val readEdit: (engine: String, rawValue: String) -> (T) -> T,
) {
    // The edit `rawValue` asks for; a value the key does not accept is rejected here.
    fun edit(engine: String, rawValue: String): (T) -> T = readEdit(engine, rawValue)
}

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

internal fun <T> intTuningField(
    key: String,
    min: Int = Int.MIN_VALUE,
    max: Int = Int.MAX_VALUE,
    update: (T, Int) -> T,
): TuningField<T> = integerTuningField(key, min, max, { it.toIntOrNull() }, update)

internal fun <T> longTuningField(
    key: String,
    min: Long = Long.MIN_VALUE,
    max: Long = Long.MAX_VALUE,
    update: (T, Long) -> T,
): TuningField<T> = integerTuningField(key, min, max, { it.toLongOrNull() }, update)

private fun <T, N : Comparable<N>> integerTuningField(
    key: String,
    min: N,
    max: N,
    parse: (String) -> N?,
    update: (T, N) -> T,
): TuningField<T> = TuningField(key) { engine, raw ->
    val parsed = parse(raw)
        ?: pipelineConfigError("tuning `$engine.$key` expects an integer, got `$raw`")
    if (parsed < min || parsed > max) {
        pipelineConfigError("tuning `$engine.$key` expects an integer in [$min, $max], got `$parsed`")
    }
    TuningEdit(parsed, update)
}

internal fun <T> doubleTuningField(
    key: String,
    min: Double = Double.NEGATIVE_INFINITY,
    max: Double = Double.POSITIVE_INFINITY,
    minInclusive: Boolean = true,
    maxInclusive: Boolean = true,
    update: (T, Double) -> T,
): TuningField<T> = TuningField(key) { engine, raw ->
    val parsed = raw.toDoubleOrNull()?.takeIf(Double::isFinite)
        ?: pipelineConfigError("tuning `$engine.$key` expects a finite number, got `$raw`")
    val normalized = if (parsed == 0.0) 0.0 else parsed
    val lowOk = if (minInclusive) normalized >= min else normalized > min
    val highOk = if (maxInclusive) normalized <= max else normalized < max
    if (!lowOk || !highOk) {
        val lo = if (minInclusive) "[" else "("
        val hi = if (maxInclusive) "]" else ")"
        pipelineConfigError("tuning `$engine.$key` expects a finite number in $lo$min, $max$hi, got `$raw`")
    }
    TuningEdit(normalized, update)
}

internal fun <T> booleanTuningField(
    key: String,
    update: (T, Boolean) -> T,
): TuningField<T> = TuningField(key) { engine, raw ->
    val parsed = when (raw) {
        "true" -> true
        "false" -> false
        else -> pipelineConfigError("tuning `$engine.$key` expects true|false, got `$raw`")
    }
    TuningEdit(parsed, update)
}

internal val BNB_TUNING_SCHEMA: TuningSchema<BnbTuning> = TuningSchema(
    engine = "bnb",
    fields = listOf(
        intTuningField("aggressive-root-cut-rounds", min = 0) { t, v -> t.copy(aggressiveRootCutRounds = v) },
        doubleTuningField("root-cut-slice-fraction", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(rootCutSliceFraction = v)
        },
        intTuningField("rounding-heuristic-full-depth", min = 0) { t, v -> t.copy(roundingHeuristicFullDepth = v) },
        longTuningField("rounding-heuristic-cadence", min = 1L) { t, v -> t.copy(roundingHeuristicCadence = v) },
        intTuningField("node-lp-compact-retired-rows", min = 1) { t, v -> t.copy(nodeLpCompactRetiredRows = v) },
        intTuningField("probe-side-node-iteration-factor", min = 1) { t, v ->
            t.copy(probeSideNodeIterationFactor = v)
        },
        intTuningField("probe-min-iterations-per-side", min = 1) { t, v ->
            t.copy(probeMinIterationsPerSide = v)
        },
        intTuningField("probe-node-budget-divisor", min = 1) { t, v ->
            t.copy(probeNodeBudgetDivisor = v)
        },
        intTuningField("spatial-node-lp-pivot-factor", min = 0) { t, v -> t.copy(spatialNodeLpPivotFactor = v) },
        intTuningField("spatial-node-lp-pivot-base", min = 0) { t, v -> t.copy(spatialNodeLpPivotBase = v) },
        intTuningField("spatial-node-lp-max-restarts", min = 0) { t, v -> t.copy(spatialNodeLpMaxRestarts = v) },
        intTuningField("spatial-max-lp-bits", min = 1) { t, v -> t.copy(spatialMaxLpBits = v) },
        intTuningField("spatial-exact-rounding-bits", min = 1, max = 62) { t, v ->
            t.copy(spatialExactRoundingBits = v)
        },
        intTuningField("spatial-max-propagation-steps", min = 1) { t, v -> t.copy(spatialMaxPropagationSteps = v) },
        intTuningField("spatial-max-exact-propagation-steps", min = 1) { t, v ->
            t.copy(spatialMaxExactPropagationSteps = v)
        },
        doubleTuningField("spatial-min-improvement", min = 0.0) { t, v -> t.copy(spatialMinImprovement = v) },
        intTuningField("polish-max-rounds", min = 0) { t, v -> t.copy(polishMaxRounds = v) },
        intTuningField("polish-max-iterations", min = 0) { t, v -> t.copy(polishMaxIterations = v) },
        doubleTuningField("polish-required-decrease", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(polishRequiredDecrease = v)
        },
        longTuningField("max-guard-coefficient", min = 1L) { t, v -> t.copy(maxGuardCoefficient = v) },
        intTuningField("frontier-refutation-max-entries", min = 1) { t, v ->
            t.copy(frontierRefutationMaxEntries = v)
        },
        longTuningField("frontier-refutation-work-divisor", min = 1L) { t, v ->
            t.copy(frontierRefutationWorkDivisor = v)
        },
        intTuningField("compact-refutation-max-depth", min = 1) { t, v -> t.copy(compactRefutationMaxDepth = v) },
        intTuningField("compact-refutation-max-visited", min = 1) { t, v -> t.copy(compactRefutationMaxVisited = v) },
    ),
)

internal val PRESOLVE_TUNING_SCHEMA: TuningSchema<PresolveTuning> = TuningSchema(
    engine = "presolve",
    fields = listOf(
        intTuningField("max-presolve-rounds", min = 0) { t, v -> t.copy(maxPresolveRounds = v) },
        intTuningField("matrix-workers", min = 1) { t, v -> t.copy(matrixWorkers = v) },
        doubleTuningField("abort-fraction", min = 0.0, max = 1.0) { t, v -> t.copy(abortFraction = v) },
        doubleTuningField("rerun-change-fraction", min = 0.0, max = 1.0) { t, v ->
            t.copy(rerunChangeFraction = v)
        },
        intTuningField("max-pass-slice-divisor", min = 1) { t, v -> t.copy(maxPassSliceDivisor = v) },
        intTuningField("max-non-shrinking-rounds", min = 1) { t, v -> t.copy(maxNonShrinkingRounds = v) },
        intTuningField("fast-pass-cooldown-divisor", min = 1) { t, v -> t.copy(fastPassCooldownDivisor = v) },
        intTuningField("max-presolve-harvest-rounds", min = 0) { t, v -> t.copy(maxPresolveHarvestRounds = v) },
        longTuningField("pre-probing-lp-budget-divisor", min = 1L) { t, v -> t.copy(preProbingLpBudgetDivisor = v) },
        intTuningField("max-fruitless-pre-bake-columns", min = 1) { t, v -> t.copy(maxFruitlessPreBakeColumns = v) },
        intTuningField("underdetermined-ratio", min = 1) { t, v -> t.copy(underdeterminedRatio = v) },
        intTuningField("occurrence-eager-remove-limit", min = 0) { t, v -> t.copy(occurrenceEagerRemoveLimit = v) },
        longTuningField("domain-carve-span-cap", min = 0L) { t, v -> t.copy(domainCarveSpanCap = v) },
        intTuningField("probe-per-var", min = 0) { t, v -> t.copy(probeBudgetPerVar = v) },
        intTuningField("probe-total", min = 0) { t, v -> t.copy(probeTotalBudget = v) },
        intTuningField("integer-probe-initial-credit", min = 0) { t, v -> t.copy(integerProbeInitialCredit = v) },
        intTuningField("integer-probe-credit-per-refutation", min = 0) { t, v ->
            t.copy(integerProbeCreditPerRefutation = v)
        },
        longTuningField("integer-probe-budget-divisor", min = 1L) { t, v -> t.copy(integerProbeBudgetDivisor = v) },
        longTuningField("probe-source-visits-per-row", min = 1L) { t, v -> t.copy(probeSourceVisitsPerRow = v) },
        intTuningField("affine-wide-fill-in", min = 0) { t, v -> t.copy(affineWideFillIn = v) },
        intTuningField("fold-absorb-cap", min = 0) { t, v -> t.copy(foldAbsorbCap = v) },
        longTuningField("sub-sum-max-scale", min = 1L) { t, v -> t.copy(subSumMaxScale = v) },
        intTuningField("max-expanded-bins", min = 0) { t, v -> t.copy(maxExpandedBins = v) },
        longTuningField("compact-expansion-table-cap", min = 0L) { t, v -> t.copy(compactExpansionTableCap = v) },
    ),
)

internal val LOCALSEARCH_TUNING_SCHEMA: TuningSchema<LocalSearchTuning> = TuningSchema(
    engine = "localsearch",
    fields = listOf(
        doubleTuningField("implied-factor-initial-weight", min = 0.0, minInclusive = false) { t, v ->
            t.copy(impliedFactorInitialWeight = v)
        },
        longTuningField("schedule-window", min = 1L) { t, v -> t.copy(scheduleWindow = v) },
        intTuningField("wide-domain-draws", min = 1) { t, v -> t.copy(wideDomainDraws = v) },
        intTuningField("anchored-draw-bits", min = 0, max = 61) { t, v -> t.copy(anchoredDrawBits = v) },
        intTuningField("scored-objective-max-batch", min = 1) { t, v -> t.copy(scoredObjectiveMaxBatch = v) },
        intTuningField("repair-max-depth", min = 0) { t, v -> t.copy(repairMaxDepth = v) },
        intTuningField("repair-max-alternatives", min = 1) { t, v -> t.copy(repairMaxAlternatives = v) },
        longTuningField("repair-max-choice-values", min = 1L) { t, v -> t.copy(repairMaxChoiceValues = v) },
        intTuningField("real-refresh-interval", min = 1) { t, v -> t.copy(realRefreshInterval = v) },
        intTuningField("real-equation-newton-rounds", min = 0) { t, v -> t.copy(realEquationNewtonRounds = v) },
        doubleTuningField("real-move-open-reach", min = 0.0, minInclusive = false) { t, v ->
            t.copy(realMoveOpenReach = v)
        },
        doubleTuningField("real-move-step-ratio", min = 1.0, minInclusive = false) { t, v ->
            t.copy(realMoveStepRatio = v)
        },
        intTuningField("default-violated-sample", min = 1) { t, v -> t.copy(defaultViolatedSample = v) },
        intTuningField("default-frontier-cap", min = 1) { t, v -> t.copy(defaultFrontierCap = v) },
        intTuningField("default-satisfied-sample", min = 1) { t, v -> t.copy(defaultSatisfiedSample = v) },
        intTuningField("default-elected-cap", min = 1) { t, v -> t.copy(defaultElectedCap = v) },
        intTuningField("default-argmin-vars", min = 1) { t, v -> t.copy(defaultArgminVars = v) },
        intTuningField("default-stall-swap-cap", min = 1) { t, v -> t.copy(defaultStallSwapCap = v) },
        intTuningField("default-pair-swap-cap", min = 1) { t, v -> t.copy(defaultPairSwapCap = v) },
        intTuningField("argmin-max-satisfied-breakpoints", min = 0) { t, v ->
            t.copy(argminMaxSatisfiedBreakpoints = v)
        },
        intTuningField("argmin-fallback-random-tries", min = 0) { t, v -> t.copy(argminFallbackRandomTries = v) },
        intTuningField("greedy-init-max-tries", min = 1) { t, v -> t.copy(greedyInitMaxTries = v) },
        intTuningField("objective-seed-max-step", min = 1) { t, v -> t.copy(objectiveSeedMaxStep = v) },
        intTuningField("stall-swap-attempts-per-swap", min = 1) { t, v -> t.copy(stallSwapAttemptsPerSwap = v) },
        intTuningField("partition-relocation-proposals", min = 0) { t, v -> t.copy(partitionRelocationProposals = v) },
        intTuningField("partition-relocation-attempts", min = 0) { t, v -> t.copy(partitionRelocationAttempts = v) },
    ),
)

internal val BACKTRACK_PARAM_FIELDS = listOf<TuningField<BacktrackParams>>(
    longTuningField("learned-memory-work", min = 0L) { t, v -> t.copy(learnedMemoryWork = v) },
    longTuningField("learned-memory-scratch-bytes", min = 0L) { t, v -> t.copy(learnedMemoryScratchBytes = v) },
    intTuningField("vivify-batch", min = 1) { t, v -> t.copy(vivifyBatch = v) },
    intTuningField("subsume-batch", min = 1) { t, v -> t.copy(subsumeBatch = v) },
    intTuningField("inprocessing-cadence", min = 1) { t, v -> t.copy(inprocessingCadence = v) },
    intTuningField("root-simplify-batch", min = 1) { t, v -> t.copy(rootSimplifyBatch = v) },
    intTuningField("root-probe-batch", min = 0) { t, v -> t.copy(rootProbeBatch = v) },
    booleanTuningField("root-probe-implications") { t, v -> t.copy(rootProbeImplications = v) },
    booleanTuningField("root-probe-binary-gate") { t, v -> t.copy(rootProbeBinaryGate = v) },
    booleanTuningField("root-probe-general-gate") { t, v -> t.copy(rootProbeGeneralGate = v) },
    longTuningField("root-probe-work", min = 1L) { t, v -> t.copy(rootProbeWork = v) },
    longTuningField("inprocessing-work", min = 0L) { t, v -> t.copy(inprocessingWork = v) },
    longTuningField("inprocessing-root-work", min = 0L) { t, v -> t.copy(inprocessingRootWork = v) },
    longTuningField("inprocessing-probe-work", min = 0L) { t, v -> t.copy(inprocessingProbeWork = v) },
    longTuningField("inprocessing-probe-interval", min = 0L) { t, v -> t.copy(inprocessingProbeInterval = v) },
    longTuningField("inprocessing-subsume-work", min = 0L) { t, v -> t.copy(inprocessingSubsumeWork = v) },
    longTuningField("inprocessing-vivify-work", min = 0L) { t, v -> t.copy(inprocessingVivifyWork = v) },
    longTuningField("inprocessing-interval", min = 0L) { t, v -> t.copy(inprocessingInterval = v) },
    intTuningField("inprocessing-growth", min = 0) { t, v -> t.copy(inprocessingGrowth = v) },
    longTuningField("inprocessing-cooldown", min = 0L) { t, v -> t.copy(inprocessingCooldown = v) },
    longTuningField("inprocessing-warmup-work", min = 0L) { t, v -> t.copy(inprocessingWarmupWork = v) },
    longTuningField("arithmetic-learning-work", min = 0L) { t, v -> t.copy(arithmeticLearningWork = v) },
    longTuningField("arithmetic-learning-allocation-bytes", min = 0L) { t, v ->
        t.copy(arithmeticLearningAllocationBytes = v)
    },
)

internal val BACKTRACK_TUNING_SCHEMA: TuningSchema<BacktrackTuning> = TuningSchema(
    engine = "backtrack",
    fields = listOf<TuningField<BacktrackTuning>>(
        intTuningField("learned-cap-admission-divisor", min = 1) { t, v -> t.copy(learnedCapAdmissionDivisor = v) },
        longTuningField("learned-reduction-interval", min = 1L) { t, v -> t.copy(learnedReductionInterval = v) },
        intTuningField("learned-idle-retired-per-mille", min = 0, max = 1000) { t, v ->
            t.copy(learnedIdleRetiredPerMille = v)
        },
        intTuningField("probe-neighborhood-clauses", min = 0) { t, v -> t.copy(probeNeighborhoodClauses = v) },
        intTuningField("probe-neighborhood-literals", min = 0) { t, v -> t.copy(probeNeighborhoodLiterals = v) },
        intTuningField("root-literal-limit", min = 1) { t, v -> t.copy(rootLiteralLimit = v) },
        intTuningField("probe-implication-limit", min = 0) { t, v -> t.copy(probeImplicationLimit = v) },
        intTuningField("subsumption-index-clauses", min = 1) { t, v -> t.copy(subsumptionIndexClauses = v) },
        longTuningField("parity-work-cap", min = 0L) { t, v -> t.copy(parityWorkCap = v) },
        longTuningField("parity-max-bytes", min = 0L) { t, v -> t.copy(parityMaxBytes = v) },
        intTuningField("parity-max-learned-binary-scan", min = 0) { t, v -> t.copy(parityMaxLearnedBinaryScan = v) },
        intTuningField("parity-max-clause-width", min = 2, max = 6) { t, v -> t.copy(parityMaxClauseWidth = v) },
        longTuningField("lp-verify-work-divisor", min = 1L) { t, v -> t.copy(lpVerifyWorkDivisor = v) },
        longTuningField("clause-primal-initial-work", min = 0L) { t, v -> t.copy(clausePrimalInitialWork = v) },
        longTuningField("clause-primal-work-divisor", min = 1L) { t, v -> t.copy(clausePrimalWorkDivisor = v) },
        intTuningField("lp-guidance-max-candidates", min = 0) { t, v -> t.copy(lpGuidanceMaxCandidates = v) },
        longTuningField("lb-tree-budget", min = 0L) { t, v -> t.copy(lbTreeBudget = v) },
        longTuningField("root-crash-work-limit", min = 1L) { t, v -> t.copy(rootCrashWorkLimit = v) },
        intTuningField("directional-history-max-depth", min = 0) { t, v -> t.copy(directionalHistoryMaxDepth = v) },
        longTuningField("checked-history-work-share", min = 1L) { t, v -> t.copy(checkedHistoryWorkShare = v) },
        longTuningField("checked-history-min-work", min = 0L) { t, v -> t.copy(checkedHistoryMinWork = v) },
        intTuningField("pump-rounds", min = 0) { t, v -> t.copy(pumpRounds = v) },
        intTuningField("pump-max-restarts", min = 0) { t, v -> t.copy(pumpMaxRestarts = v) },
        intTuningField("pump-min-flip", min = 1) { t, v -> t.copy(pumpMinFlip = v) },
        longTuningField("pump-assembly-max-storage-units", min = 0L) { t, v ->
            t.copy(pumpAssemblyMaxStorageUnits = v)
        },
        longTuningField("pump-component-storage-bytes", min = 0L) { t, v -> t.copy(pumpComponentStorageBytes = v) },
        doubleTuningField("regression-prop-squash", min = 0.0, minInclusive = false) { t, v ->
            t.copy(regressionPropSquash = v)
        },
        doubleTuningField("regression-activity-decay", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(regressionActivityDecay = v)
        },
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
        longTuningField("slice-work", min = 1L) { t, v -> t.copy(sliceWork = v) },
        longTuningField("slice-max-work", min = 1L) { t, v -> t.copy(maxSliceWork = v) },
        doubleTuningField("slice-growth", min = 1.0) { t, v -> t.copy(sliceGrowth = v) },
        doubleTuningField("phase-retention", min = 0.0, max = 1.0) { t, v -> t.copy(phaseRetention = v) },
        intTuningField("reseed-stale-threshold", min = 0) { t, v -> t.copy(reseedStaleThreshold = v) },
        longTuningField("companion-active-ms", min = 1L, max = 60_000L) { t, v -> t.copy(companionActiveMillis = v) },
    ),
)

private val LP_ENGINE_FIELDS = listOf<TuningField<LpEngineTuning>>(
    intTuningField("default-refactor-update-limit", min = 1) { t, v -> t.copy(defaultRefactorUpdateLimit = v) },
    doubleTuningField("refactor-relative-residual-tolerance", min = 0.0, minInclusive = false) { t, v ->
        t.copy(refactorRelativeResidualTolerance = v)
    },
    intTuningField("bland-stall-base", min = 0) { t, v -> t.copy(blandStallBase = v) },
    intTuningField("primal-refresh-interval", min = 1) { t, v -> t.copy(primalRefreshInterval = v) },
    intTuningField("dual-stall-threshold", min = 1) { t, v -> t.copy(dualStallThreshold = v) },
    intTuningField("dual-stall-max-threshold", min = 1) { t, v -> t.copy(dualStallMaxThreshold = v) },
    intTuningField("dual-stall-relief", min = 0) { t, v -> t.copy(dualStallRelief = v) },
    intTuningField("theory-sample-limit", min = 1) { t, v -> t.copy(theorySampleLimit = v) },
    doubleTuningField("devex-weight-threshold", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
        t.copy(devexWeightThreshold = v)
    },
    doubleTuningField("dse-min-weight", min = 0.0, minInclusive = false) { t, v -> t.copy(dseMinWeight = v) },
    intTuningField("dse-min-adaptive-rows", min = 1) { t, v -> t.copy(dseMinAdaptiveRows = v) },
    doubleTuningField("dse-max-density", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
        t.copy(dseMaxDensity = v)
    },
    intTuningField("dse-dense-switch-count", min = 1) { t, v -> t.copy(dseDenseSwitchCount = v) },
    intTuningField("min-indexed-leaving-rows", min = 1) { t, v -> t.copy(minIndexedLeavingRows = v) },
    doubleTuningField("dual-pivot-row-dense-ratio", min = 0.0, minInclusive = false) { t, v ->
        t.copy(dualPivotRowDenseRatio = v)
    },
    doubleTuningField("min-crash-pivot-ratio", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
        t.copy(minCrashPivotRatio = v)
    },
    doubleTuningField("artificial-bound-factor", min = 1.0, minInclusive = false) { t, v ->
        t.copy(artificialBoundFactor = v)
    },
    doubleTuningField("artificial-bound-floor", min = 0.0, minInclusive = false) { t, v ->
        t.copy(artificialBoundFloor = v)
    },
    doubleTuningField("artificial-bound-ceiling", min = 0.0, minInclusive = false) { t, v ->
        t.copy(artificialBoundCeiling = v)
    },
    intTuningField("perturbation-max-rounds", min = 0) { t, v -> t.copy(perturbationMaxRounds = v) },
    doubleTuningField("perturbation-base-scale", min = 0.0, minInclusive = false) { t, v ->
        t.copy(perturbationBaseScale = v)
    },
    doubleTuningField("perturbation-max-heal-ratio", min = 0.0, minInclusive = false) { t, v ->
        t.copy(perturbationMaxHealRatio = v)
    },
    doubleTuningField("exact-dual-budget-fraction", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
        t.copy(exactDualBudgetFraction = v)
    },
    intTuningField("cleanup-pivots", min = 0) { t, v -> t.copy(cleanupPivots = v) },
    intTuningField("exact-dual-first-attempt-bits", min = 1) { t, v -> t.copy(exactDualFirstAttemptBits = v) },
    intTuningField("exact-dual-precision-margin", min = 0) { t, v -> t.copy(exactDualPrecisionMargin = v) },
    intTuningField("exact-dual-min-gain-bits", min = 1) { t, v -> t.copy(exactDualMinGainBits = v) },
    intTuningField("exact-dual-stall-steps", min = 1) { t, v -> t.copy(exactDualStallSteps = v) },
    longTuningField("reconstruction-max-denominator", min = 1L) { t, v -> t.copy(reconstructionMaxDenominator = v) },
    intTuningField("reconstruction-floor-bits", min = 1, max = 60) { t, v -> t.copy(reconstructionFloorBits = v) },
    intTuningField("open-pivot-max-cells", min = 0) { t, v -> t.copy(openPivotMaxCells = v) },
    intTuningField("max-point-repairs", min = 0) { t, v -> t.copy(maxPointRepairs = v) },
    intTuningField("max-point-repair-candidates", min = 0) { t, v -> t.copy(maxPointRepairCandidates = v) },
    intTuningField("sparse-point-recovery-min-rows", min = 0) { t, v -> t.copy(sparsePointRecoveryMinRows = v) },
    intTuningField("default-dual-scale-bits", min = 0, max = MAX_DUAL_SCALE_BITS) { t, v ->
        t.copy(defaultDualScaleBits = v)
    },
    intTuningField("max-exact-farkas-folds", min = 0) { t, v -> t.copy(maxExactFarkasFolds = v) },
    doubleTuningField("tableau-min-violation", min = 0.0, minInclusive = false) { t, v ->
        t.copy(tableauMinViolation = v)
    },
    intTuningField("max-tableau-cut-divisors", min = 0) { t, v -> t.copy(maxTableauCutDivisors = v) },
    longTuningField("max-component-deduction-cache-bytes", min = 0L) { t, v ->
        t.copy(maxComponentDeductionCacheBytes = v)
    },
    intTuningField("max-unadmitted-component-owners", min = 1) { t, v -> t.copy(maxUnadmittedComponentOwners = v) },
)

private val LP_BOUNDING_FIELDS = listOf<TuningField<LpBoundingTuning>>(
    intTuningField("ladder-warmup", min = 1) { t, v -> t.copy(ladderWarmup = v) },
    intTuningField("ladder-window", min = 1) { t, v -> t.copy(ladderWindow = v) },
    intTuningField("ladder-reprobe-base", min = 1) { t, v -> t.copy(ladderReprobeBase = v) },
    intTuningField("ladder-reprobe-max", min = 1) { t, v -> t.copy(ladderReprobeMax = v) },
    intTuningField("ladder-cut-cost-weight", min = 1) { t, v -> t.copy(ladderCutCostWeight = v) },
    longTuningField("min-node-work-ops", min = 1L) { t, v -> t.copy(minNodeWorkOps = v) },
    longTuningField("max-node-work-ops", min = 1L) { t, v -> t.copy(maxNodeWorkOps = v) },
    longTuningField("initial-node-work-ops", min = 1L) { t, v -> t.copy(initialNodeWorkOps = v) },
    longTuningField("size-budget-extent-factor", min = 1L) { t, v -> t.copy(sizeBudgetExtentFactor = v) },
    doubleTuningField("work-budget-degenerate-share", min = 0.0, max = 1.0) { t, v ->
        t.copy(workBudgetDegenerateShare = v)
    },
    intTuningField("work-budget-shrink-scale", min = 1) { t, v -> t.copy(workBudgetShrinkScale = v) },
    intTuningField("gated-update-limit", min = 1) { t, v -> t.copy(gatedUpdateLimit = v) },
    longTuningField("sparse-lp-max-work", min = 0L) { t, v -> t.copy(sparseLpMaxWork = v) },
    longTuningField("sparse-lp-max-factor-entries", min = 0L) { t, v -> t.copy(sparseLpMaxFactorEntries = v) },
    longTuningField("sparse-lp-max-factor-work", min = 0L) { t, v -> t.copy(sparseLpMaxFactorWork = v) },
    longTuningField("sparse-lp-max-preparation-work", min = 0L) { t, v -> t.copy(sparseLpMaxPreparationWork = v) },
    longTuningField("root-primal-guidance-bytes", min = 0L) { t, v -> t.copy(rootPrimalGuidanceBytes = v) },
    longTuningField("root-progress-check-work", min = 0L) { t, v -> t.copy(rootProgressCheckWork = v) },
    intTuningField("gomory-cuts-per-round", min = 0) { t, v -> t.copy(gomoryCutsPerRound = v) },
    intTuningField("search-cut-rounds", min = 0) { t, v -> t.copy(searchCutRounds = v) },
    intTuningField("min-row-generation-batch", min = 1) { t, v -> t.copy(minRowGenerationBatch = v) },
    longTuningField("max-proof-row-bytes", min = 0L) { t, v -> t.copy(maxProofRowBytes = v) },
    intTuningField("lp-nogood-pool-default-cap", min = 0) { t, v -> t.copy(lpNogoodPoolDefaultCap = v) },
    intTuningField("shave-max-iters", min = 0) { t, v -> t.copy(shaveMaxIters = v) },
    intTuningField("obbt-max-vars", min = 0) { t, v -> t.copy(obbtMaxVars = v) },
    longTuningField("lp-harvest-max-relaxation-cost", min = 0L) { t, v -> t.copy(lpHarvestMaxRelaxationCost = v) },
    longTuningField("min-component-cells", min = 0L) { t, v -> t.copy(minComponentCells = v) },
    longTuningField("max-component-bytes", min = 0L) { t, v -> t.copy(maxComponentBytes = v) },
    intTuningField("max-reuse-components", min = 0) { t, v -> t.copy(maxReuseComponents = v) },
    longTuningField("max-component-preparation-work", min = 0L) { t, v -> t.copy(maxComponentPreparationWork = v) },
    intTuningField("component-ladder-window", min = 1) { t, v -> t.copy(componentLadderWindow = v) },
    intTuningField("component-checks-per-offer", min = 1) { t, v -> t.copy(componentChecksPerOffer = v) },
    longTuningField("component-restoration-work-per-check", min = 0L) { t, v ->
        t.copy(componentRestorationWorkPerCheck = v)
    },
    longTuningField("component-refutation-margin", min = 0L) { t, v -> t.copy(componentRefutationMargin = v) },
    intTuningField("max-proof-components", min = 0) { t, v -> t.copy(maxProofComponents = v) },
    intTuningField("max-proof-dimension", min = 0) { t, v -> t.copy(maxProofDimension = v) },
)

private val LP_CUT_FIELDS = listOf<TuningField<CutTuning>>(
    intTuningField("cut-pool-max-cuts", min = 0) { t, v -> t.copy(cutPoolMaxCuts = v) },
    longTuningField("cut-pool-max-preparation-units", min = 0L) { t, v -> t.copy(cutPoolMaxPreparationUnits = v) },
    doubleTuningField("cut-pool-min-orthogonality", min = 0.0, max = 1.0) { t, v ->
        t.copy(cutPoolMinOrthogonality = v)
    },
    doubleTuningField("cut-activity-decay", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
        t.copy(cutActivityDecay = v)
    },
    intTuningField("cut-pool-max-consecutive-inactive", min = 1) { t, v -> t.copy(cutPoolMaxConsecutiveInactive = v) },
    intTuningField("max-aggregation-rows", min = 0) { t, v -> t.copy(maxAggregationRows = v) },
    intTuningField("max-aggregation-cuts", min = 0) { t, v -> t.copy(maxAggregationCuts = v) },
    intTuningField("max-assignment-values", min = 0) { t, v -> t.copy(maxAssignmentValues = v) },
    intTuningField("max-circuit-cuts", min = 0) { t, v -> t.copy(maxCircuitCuts = v) },
    intTuningField("max-gcc-vars", min = 0) { t, v -> t.copy(maxGccVars = v) },
    intTuningField("max-gcc-values", min = 0) { t, v -> t.copy(maxGccValues = v) },
    intTuningField("max-implied-bound-candidates", min = 0) { t, v -> t.copy(maxImpliedBoundCandidates = v) },
    longTuningField("max-cover-lift-capacity", min = 0L) { t, v -> t.copy(maxCoverLiftCapacity = v) },
    intTuningField("model-cut-max-mir-rows", min = 0) { t, v -> t.copy(modelCutMaxMirRows = v) },
    intTuningField("model-cut-max-row-width", min = 0) { t, v -> t.copy(modelCutMaxRowWidth = v) },
    intTuningField("model-cut-max-pair-rows", min = 0) { t, v -> t.copy(modelCutMaxPairRows = v) },
    intTuningField("model-cut-max-divisors-per-row", min = 0) { t, v -> t.copy(modelCutMaxDivisorsPerRow = v) },
    intTuningField("model-cut-max-candidates", min = 0) { t, v -> t.copy(modelCutMaxCandidates = v) },
    intTuningField("model-cut-max-cuts", min = 0) { t, v -> t.copy(modelCutMaxCuts = v) },
    longTuningField("model-cut-max-int-coeff", min = 1L) { t, v -> t.copy(modelCutMaxIntCoeff = v) },
    longTuningField("model-cut-max-int-rhs", min = 1L) { t, v -> t.copy(modelCutMaxIntRhs = v) },
    intTuningField("model-cut-max-exact-bits", min = 1) { t, v -> t.copy(modelCutMaxExactBits = v) },
    intTuningField("default-root-cut-rounds", min = 0) { t, v -> t.copy(defaultRootCutRounds = v) },
    intTuningField("max-root-cuts-per-round", min = 0) { t, v -> t.copy(maxRootCutsPerRound = v) },
    intTuningField("max-root-cuts", min = 0) { t, v -> t.copy(maxRootCuts = v) },
    longTuningField("root-cut-work-limit", min = 0L) { t, v -> t.copy(rootCutWorkLimit = v) },
    doubleTuningField("min-cut-efficacy", min = 0.0) { t, v -> t.copy(minCutEfficacy = v) },
    doubleTuningField("cut-tailing-off-relative", min = 0.0) { t, v -> t.copy(cutTailingOffRelative = v) },
    doubleTuningField(
        "model-cut-min-fractional-part",
        min = 0.0,
        max = 0.5,
        minInclusive = false,
        maxInclusive = false,
    ) { t, v ->
        t.copy(modelCutMinFractionalPart = v)
    },
    doubleTuningField("scheduling-completion-min-gap", min = 0.0) { t, v -> t.copy(schedulingCompletionMinGap = v) },
)

private val LP_RELAXATION_FIELDS = listOf<TuningField<LpRelaxationTuning>>(
    intTuningField("hull-compact-max-columns", min = 0) { t, v -> t.copy(hullCompactMaxColumns = v) },
    intTuningField("hull-expanded-max-columns", min = 0) { t, v -> t.copy(hullExpandedMaxColumns = v) },
    intTuningField("max-rlt-row", min = 0) { t, v -> t.copy(maxRltRow = v) },
    intTuningField("max-rlt-columns", min = 0) { t, v -> t.copy(maxRltColumns = v) },
    intTuningField("max-ti-horizon", min = 0) { t, v -> t.copy(maxTiHorizon = v) },
    intTuningField("max-cumulative-row-tasks", min = 0) { t, v -> t.copy(maxCumulativeRowTasks = v) },
    intTuningField("min-makespan-cover", min = 1) { t, v -> t.copy(minMakespanCover = v) },
    intTuningField("max-makespan-vars", min = 0) { t, v -> t.copy(maxMakespanVars = v) },
    longTuningField("makespan-link-rounds", min = 0L) { t, v -> t.copy(makespanLinkRounds = v) },
)

internal val LP_TUNING_SCHEMA: TuningSchema<LpTuning> = TuningSchema(
    engine = "lp",
    fields = listOf<TuningField<LpTuning>>(
        intTuningField("obbt-max-lp-rows", min = 0) { t, v -> t.copy(obbtMaxLpRows = v) },
        intTuningField("obbt-neighborhood-rows", min = 1) { t, v -> t.copy(obbtNeighborhoodRows = v) },
        intTuningField("fbbt-max-passes", min = 0) { t, v -> t.copy(fbbtMaxPasses = v) },
        intTuningField("max-refutation-rounds", min = 0) { t, v -> t.copy(maxRefutationRounds = v) },
        intTuningField("max-refutation-eliminations", min = 0) { t, v -> t.copy(maxRefutationEliminations = v) },
        intTuningField("max-refutation-row-terms", min = 1) { t, v -> t.copy(maxRefutationRowTerms = v) },
        longTuningField("source-lp-work-quantum", min = 1L) { t, v -> t.copy(sourceLpWorkQuantum = v) },
        intTuningField("source-lp-operations", min = 0) { t, v -> t.copy(sourceLpMaxOperations = v) },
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
            validateLp(tuning.lp)
            validatePortfolio(tuning.portfolio)
            return tuning
        }

        private fun validatePortfolio(portfolio: PortfolioTuning) {
            if (portfolio.maxSliceWork < portfolio.sliceWork) {
                pipelineConfigError(
                    "tuning `portfolio.slice-max-work` (${portfolio.maxSliceWork}) must be >= " +
                        "`portfolio.slice-work` (${portfolio.sliceWork})",
                )
            }
        }

        private fun validateLp(lp: LpTuning) {
            if (lp.engine.artificialBoundCeiling < lp.engine.artificialBoundFloor) {
                pipelineConfigError(
                    "tuning `lp.artificial-bound-ceiling` (${lp.engine.artificialBoundCeiling}) must be >= " +
                        "`lp.artificial-bound-floor` (${lp.engine.artificialBoundFloor})",
                )
            }
            if (lp.bounding.maxNodeWorkOps < lp.bounding.minNodeWorkOps) {
                pipelineConfigError(
                    "tuning `lp.max-node-work-ops` (${lp.bounding.maxNodeWorkOps}) must be >= " +
                        "`lp.min-node-work-ops` (${lp.bounding.minNodeWorkOps})",
                )
            }
            if (lp.bounding.initialNodeWorkOps !in lp.bounding.minNodeWorkOps..lp.bounding.maxNodeWorkOps) {
                pipelineConfigError(
                    "tuning `lp.initial-node-work-ops` (${lp.bounding.initialNodeWorkOps}) must be in " +
                        "[${lp.bounding.minNodeWorkOps}, ${lp.bounding.maxNodeWorkOps}]",
                )
            }
            if (lp.bounding.ladderReprobeMax < lp.bounding.ladderReprobeBase) {
                pipelineConfigError(
                    "tuning `lp.ladder-reprobe-max` (${lp.bounding.ladderReprobeMax}) must be >= " +
                        "`lp.ladder-reprobe-base` (${lp.bounding.ladderReprobeBase})",
                )
            }
            if (lp.cut.maxRootCutsPerRound > lp.cut.maxRootCuts) {
                pipelineConfigError(
                    "tuning `lp.max-root-cuts-per-round` (${lp.cut.maxRootCutsPerRound}) must be <= " +
                        "`lp.max-root-cuts` (${lp.cut.maxRootCuts})",
                )
            }
        }
    }
}
