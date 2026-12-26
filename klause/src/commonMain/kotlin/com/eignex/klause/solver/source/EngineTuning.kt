package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.MAX_DUAL_SCALE_BITS
import com.eignex.klause.presolve.PresolveTuning

// Reflection-free KMP parser and registry for internal `--tune <engine>.<key>=<value>` overrides.
// Parses once at plan construction via `.copy(...)` and stays hidden from the public `ExecutionOption` surface.
internal class TuningField<T>(
    val key: String,
    private val applyValue: (T, String, String) -> T,
) {
    fun apply(current: T, engine: String, rawValue: String): T = applyValue(current, engine, rawValue)
}

internal class TuningSchema<T>(
    val engine: String,
    val default: T,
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
        return field.apply(current, engine, rawValue)
    }
}

internal fun <T> intTuningField(
    key: String,
    min: Int = Int.MIN_VALUE,
    max: Int = Int.MAX_VALUE,
    update: (T, Int) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = raw.toIntOrNull()
        ?: pipelineConfigError("tuning `$engine.$key` expects an integer, got `$raw`")
    if (parsed < min || parsed > max) {
        pipelineConfigError("tuning `$engine.$key` expects an integer in [$min, $max], got `$parsed`")
    }
    update(current, parsed)
}

internal fun <T> longTuningField(
    key: String,
    min: Long = Long.MIN_VALUE,
    max: Long = Long.MAX_VALUE,
    update: (T, Long) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = raw.toLongOrNull()
        ?: pipelineConfigError("tuning `$engine.$key` expects an integer, got `$raw`")
    if (parsed < min || parsed > max) {
        pipelineConfigError("tuning `$engine.$key` expects an integer in [$min, $max], got `$parsed`")
    }
    update(current, parsed)
}

internal fun <T> doubleTuningField(
    key: String,
    min: Double = Double.NEGATIVE_INFINITY,
    max: Double = Double.POSITIVE_INFINITY,
    minInclusive: Boolean = true,
    maxInclusive: Boolean = true,
    update: (T, Double) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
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
    update(current, normalized)
}

internal fun <T> booleanTuningField(
    key: String,
    update: (T, Boolean) -> T,
): TuningField<T> = TuningField(key) { current, engine, raw ->
    val parsed = when (raw) {
        "true" -> true
        "false" -> false
        else -> pipelineConfigError("tuning `$engine.$key` expects true|false, got `$raw`")
    }
    update(current, parsed)
}

internal val BNB_TUNING_SCHEMA: TuningSchema<BnbTuning> = TuningSchema(
    engine = "bnb",
    default = BnbTuning.DEFAULT,
    fields = listOf(
        intTuningField("aggressive-root-cut-rounds", min = 0) { t, v -> t.copy(aggressiveRootCutRounds = v) },
        doubleTuningField("root-cut-slice-fraction", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(rootCutSliceFraction = v)
        },
        intTuningField("rounding-heuristic-full-depth", min = 0) { t, v -> t.copy(roundingHeuristicFullDepth = v) },
        longTuningField("rounding-heuristic-cadence", min = 1L) { t, v -> t.copy(roundingHeuristicCadence = v) },
        doubleTuningField("default-pseudocost", min = 0.0, minInclusive = false) { t, v ->
            t.copy(defaultPseudocost = v)
        },
        doubleTuningField("pseudocost-score-floor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(pseudocostScoreFloor = v)
        },
        intTuningField("node-lp-compact-retired-rows", min = 1) { t, v -> t.copy(nodeLpCompactRetiredRows = v) },
        intTuningField("spatial-max-lp-bits", min = 1) { t, v -> t.copy(spatialMaxLpBits = v) },
        intTuningField("spatial-exact-cut-anchor-max-bits", min = 1) { t, v ->
            t.copy(spatialExactCutAnchorMaxBits = v)
        },
        intTuningField("spatial-exact-bound-max-bits", min = 1) { t, v -> t.copy(spatialExactBoundMaxBits = v) },
        intTuningField("spatial-exact-rounding-bits", min = 1, max = 62) { t, v ->
            t.copy(spatialExactRoundingBits = v)
        },
        intTuningField("spatial-max-propagation-steps", min = 1) { t, v -> t.copy(spatialMaxPropagationSteps = v) },
        intTuningField("spatial-max-exact-propagation-steps", min = 1) { t, v ->
            t.copy(spatialMaxExactPropagationSteps = v)
        },
        doubleTuningField("spatial-min-improvement", min = 0.0) { t, v -> t.copy(spatialMinImprovement = v) },
        doubleTuningField("spatial-min-exact-improvement", min = 0.0) { t, v ->
            t.copy(spatialMinExactImprovement = v)
        },
        intTuningField("polish-max-rounds", min = 0) { t, v -> t.copy(polishMaxRounds = v) },
        intTuningField("polish-max-iterations", min = 0) { t, v -> t.copy(polishMaxIterations = v) },
        doubleTuningField("polish-required-decrease", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(polishRequiredDecrease = v)
        },
        doubleTuningField(
            "polish-gradient-decrease",
            min = 0.0,
            max = 1.0,
            minInclusive = false,
            maxInclusive = false,
        ) { t, v -> t.copy(polishGradientDecrease = v) },
        intTuningField("polish-initial-entries", min = 1) { t, v -> t.copy(polishInitialEntries = v) },
        intTuningField("polish-initial-rows", min = 1) { t, v -> t.copy(polishInitialRows = v) },
        intTuningField("polish-entries-per-charge", min = 1) { t, v -> t.copy(polishEntriesPerCharge = v) },
        longTuningField("max-guard-coefficient", min = 1L) { t, v -> t.copy(maxGuardCoefficient = v) },
        intTuningField("frontier-refutation-max-entries", min = 1) { t, v ->
            t.copy(frontierRefutationMaxEntries = v)
        },
        longTuningField("frontier-refutation-max-work", min = 0L) { t, v -> t.copy(frontierRefutationMaxWork = v) },
        intTuningField("frontier-refutation-max-verify-steps", min = 1) { t, v ->
            t.copy(frontierRefutationMaxVerifySteps = v)
        },
        longTuningField("frontier-refutation-max-verify-polls", min = 1L) { t, v ->
            t.copy(frontierRefutationMaxVerifyPolls = v)
        },
        intTuningField("compact-refutation-max-depth", min = 1) { t, v -> t.copy(compactRefutationMaxDepth = v) },
        intTuningField("compact-refutation-max-visited", min = 1) { t, v -> t.copy(compactRefutationMaxVisited = v) },
    ),
)

internal val PRESOLVE_TUNING_SCHEMA: TuningSchema<PresolveTuning> = TuningSchema(
    engine = "presolve",
    default = PresolveTuning.DEFAULT,
    fields = listOf(
        intTuningField("max-presolve-rounds", min = 0) { t, v -> t.copy(maxPresolveRounds = v) },
        doubleTuningField("rerun-change-fraction", min = 0.0, max = 1.0) { t, v ->
            t.copy(rerunChangeFraction = v)
        },
        intTuningField("max-pass-slice-divisor", min = 1) { t, v -> t.copy(maxPassSliceDivisor = v) },
        intTuningField("max-presolve-harvest-rounds", min = 0) { t, v -> t.copy(maxPresolveHarvestRounds = v) },
        longTuningField("pre-probing-lp-budget-divisor", min = 1L) { t, v -> t.copy(preProbingLpBudgetDivisor = v) },
        intTuningField("max-fruitless-pre-bake-columns", min = 1) { t, v -> t.copy(maxFruitlessPreBakeColumns = v) },
        longTuningField("default-pass-base-work-weight", min = 1L) { t, v -> t.copy(defaultPassBaseWorkWeight = v) },
        longTuningField("root-construction-weight", min = 1L) { t, v -> t.copy(rootConstructionWeight = v) },
        longTuningField("root-propagation-weight", min = 1L) { t, v -> t.copy(rootPropagationWeight = v) },
        intTuningField("underdetermined-ratio", min = 1) { t, v -> t.copy(underdeterminedRatio = v) },
        intTuningField("occurrence-eager-remove-limit", min = 0) { t, v -> t.copy(occurrenceEagerRemoveLimit = v) },
        longTuningField("diophantine-domain-span-cap", min = 0L) { t, v -> t.copy(diophantineDomainSpanCap = v) },
        longTuningField("parallel-rows-work-weight", min = 1L) { t, v -> t.copy(parallelRowsWorkWeight = v) },
        intTuningField("capped-probe-budget-per-var", min = 0) { t, v -> t.copy(cappedProbeBudgetPerVar = v) },
        intTuningField("capped-probe-total-budget", min = 0) { t, v -> t.copy(cappedProbeTotalBudget = v) },
        intTuningField("aggressive-probe-budget-per-var", min = 0) { t, v -> t.copy(aggressiveProbeBudgetPerVar = v) },
        intTuningField("aggressive-probe-total-budget", min = 0) { t, v -> t.copy(aggressiveProbeTotalBudget = v) },
        intTuningField("integer-probe-initial-credit", min = 0) { t, v -> t.copy(integerProbeInitialCredit = v) },
        intTuningField("integer-probe-credit-per-refutation", min = 0) { t, v ->
            t.copy(integerProbeCreditPerRefutation = v)
        },
        longTuningField("integer-probe-budget-divisor", min = 1L) { t, v -> t.copy(integerProbeBudgetDivisor = v) },
        longTuningField("probe-source-work-weight", min = 1L) { t, v -> t.copy(probeSourceWorkWeight = v) },
        longTuningField("probe-source-visits-per-row", min = 1L) { t, v -> t.copy(probeSourceVisitsPerRow = v) },
        doubleTuningField("probe-real-min-abs", min = 0.0) { t, v -> t.copy(probeRealMinAbs = v) },
        doubleTuningField("probe-real-min-rel", min = 0.0) { t, v -> t.copy(probeRealMinRel = v) },
        longTuningField("implication-graph-work-weight", min = 1L) { t, v -> t.copy(implicationGraphWorkWeight = v) },
        longTuningField("bce-work-weight", min = 1L) { t, v -> t.copy(bceWorkWeight = v) },
        longTuningField("bve-work-weight", min = 1L) { t, v -> t.copy(bveWorkWeight = v) },
        longTuningField("amo-match-work-weight", min = 1L) { t, v -> t.copy(amoMatchWorkWeight = v) },
        longTuningField("amo-index-work-per-literal", min = 1L) { t, v -> t.copy(amoIndexWorkPerLiteral = v) },
        longTuningField("amo-footprint-work-per-literal", min = 1L) { t, v ->
            t.copy(amoFootprintWorkPerLiteral = v)
        },
        longTuningField("amo-collect-work-per-slot", min = 1L) { t, v -> t.copy(amoCollectWorkPerSlot = v) },
        longTuningField("dominance-safety-visit-work", min = 1L) { t, v -> t.copy(dominanceSafetyVisitWork = v) },
        longTuningField("symmetry-key-work-weight", min = 1L) { t, v -> t.copy(symmetryKeyWorkWeight = v) },
        intTuningField("residue-domain-span-cap", min = 0) { t, v -> t.copy(residueDomainSpanCap = v) },
        intTuningField("affine-wide-fill-in", min = 0) { t, v -> t.copy(affineWideFillIn = v) },
        intTuningField("fold-absorb-cap", min = 0) { t, v -> t.copy(foldAbsorbCap = v) },
        longTuningField("affine-work-weight", min = 1L) { t, v -> t.copy(affineWorkWeight = v) },
        longTuningField("equality-row-read-work-weight", min = 1L) { t, v -> t.copy(equalityRowReadWorkWeight = v) },
        longTuningField("sub-sum-max-scale", min = 1L) { t, v -> t.copy(subSumMaxScale = v) },
        longTuningField("projection-work-weight", min = 1L) { t, v -> t.copy(projectionWorkWeight = v) },
        longTuningField("structural-work-weight", min = 1L) { t, v -> t.copy(structuralWorkWeight = v) },
        longTuningField("comparison-fold-work-weight", min = 1L) { t, v -> t.copy(comparisonFoldWorkWeight = v) },
        longTuningField("duplicate-columns-work-weight", min = 1L) { t, v -> t.copy(duplicateColumnsWorkWeight = v) },
        longTuningField("compact-expansion-work-weight", min = 1L) { t, v -> t.copy(compactExpansionWorkWeight = v) },
        intTuningField("max-expanded-bins", min = 0) { t, v -> t.copy(maxExpandedBins = v) },
        longTuningField("complement-expand-cap", min = 0L) { t, v -> t.copy(complementExpandCap = v) },
        longTuningField("dense-regular-cap", min = 0L) { t, v -> t.copy(denseRegularCap = v) },
        longTuningField("reified-expansion-work-weight", min = 1L) { t, v -> t.copy(reifiedExpansionWorkWeight = v) },
        longTuningField("subset-work-weight", min = 1L) { t, v -> t.copy(subsetWorkWeight = v) },
    ),
)

internal val LOCALSEARCH_TUNING_SCHEMA: TuningSchema<LocalSearchTuning> = TuningSchema(
    engine = "localsearch",
    default = LocalSearchTuning.DEFAULT,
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
        intTuningField("power-repair-max-depth", min = 0) { t, v -> t.copy(powerRepairMaxDepth = v) },
        intTuningField("element-repair-max-positions", min = 0) { t, v -> t.copy(elementRepairMaxPositions = v) },
        intTuningField("literal-channel-max-visits", min = 0) { t, v -> t.copy(literalChannelMaxVisits = v) },
        intTuningField("product-repair-max-per-predicate", min = 0) { t, v ->
            t.copy(productRepairMaxPerPredicate = v)
        },
        longTuningField("affine-index-max-coordinate-values", min = 1L) { t, v ->
            t.copy(affineIndexMaxCoordinateValues = v)
        },
        intTuningField("affine-index-max-alias-depth", min = 0) { t, v -> t.copy(affineIndexMaxAliasDepth = v) },
        intTuningField("boolean-definition-max-fold-parts", min = 0) { t, v ->
            t.copy(booleanDefinitionMaxFoldParts = v)
        },
        intTuningField("boolean-definition-max-visits", min = 0) { t, v -> t.copy(booleanDefinitionMaxVisits = v) },
        longTuningField("boolean-definition-max-membership-scan", min = 0L) { t, v ->
            t.copy(booleanDefinitionMaxMembershipScan = v)
        },
        intTuningField("boolean-definition-max-implied-scan", min = 0) { t, v ->
            t.copy(booleanDefinitionMaxImpliedScan = v)
        },
        intTuningField("boolean-definition-max-implied-rows", min = 0) { t, v ->
            t.copy(booleanDefinitionMaxImpliedRows = v)
        },
        intTuningField("max-element-preserving-probes", min = 0) { t, v -> t.copy(maxElementPreservingProbes = v) },
        intTuningField("max-preserved-element-selections", min = 0) { t, v ->
            t.copy(maxPreservedElementSelections = v)
        },
        intTuningField("real-refresh-interval", min = 1) { t, v -> t.copy(realRefreshInterval = v) },
        intTuningField("real-equation-newton-rounds", min = 0) { t, v -> t.copy(realEquationNewtonRounds = v) },
        doubleTuningField("real-move-open-reach", min = 0.0, minInclusive = false) { t, v ->
            t.copy(realMoveOpenReach = v)
        },
        doubleTuningField("real-move-step-ratio", min = 1.0, minInclusive = false) { t, v ->
            t.copy(realMoveStepRatio = v)
        },
        doubleTuningField("real-pivot-weight", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(realPivotWeight = v)
        },
        doubleTuningField("real-result-weight", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(realResultWeight = v)
        },
        doubleTuningField("real-resolve-weight", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(realResolveWeight = v)
        },
        doubleTuningField("real-shortest-step", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(realShortestStep = v)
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
        doubleTuningField("default-metropolis-temperature", min = 0.0, minInclusive = false) { t, v ->
            t.copy(defaultMetropolisTemperature = v)
        },
    ),
)

internal val BACKTRACK_TUNING_SCHEMA: TuningSchema<BacktrackTuning> = TuningSchema(
    engine = "backtrack",
    default = BacktrackTuning.DEFAULT,
    fields = listOf(
        intTuningField("learned-cap-admission-divisor", min = 1) { t, v -> t.copy(learnedCapAdmissionDivisor = v) },
        longTuningField("learned-first-reduction-conflicts", min = 1L) { t, v ->
            t.copy(learnedFirstReductionConflicts = v)
        },
        longTuningField("learned-reduction-interval-increment", min = 0L) { t, v ->
            t.copy(learnedReductionIntervalIncrement = v)
        },
        intTuningField("learned-idle-retired-per-mille", min = 0, max = 1000) { t, v ->
            t.copy(learnedIdleRetiredPerMille = v)
        },
        intTuningField("probe-neighborhood-clauses", min = 0) { t, v -> t.copy(probeNeighborhoodClauses = v) },
        intTuningField("probe-neighborhood-literals", min = 0) { t, v -> t.copy(probeNeighborhoodLiterals = v) },
        intTuningField("root-literal-limit", min = 1) { t, v -> t.copy(rootLiteralLimit = v) },
        intTuningField("probe-implication-limit", min = 0) { t, v -> t.copy(probeImplicationLimit = v) },
        intTuningField("subsumption-index-clauses", min = 1) { t, v -> t.copy(subsumptionIndexClauses = v) },
        longTuningField("parity-work-cap", min = 0L) { t, v -> t.copy(parityWorkCap = v) },
        longTuningField("parity-max-scratch-bytes", min = 0L) { t, v -> t.copy(parityMaxScratchBytes = v) },
        longTuningField("parity-max-attach-bytes", min = 0L) { t, v -> t.copy(parityMaxAttachBytes = v) },
        intTuningField("parity-max-learned-binary-scan", min = 0) { t, v -> t.copy(parityMaxLearnedBinaryScan = v) },
        longTuningField("lp-verify-budget-millis", min = 0L) { t, v -> t.copy(lpVerifyBudgetMillis = v) },
        longTuningField("clause-primal-initial-work", min = 0L) { t, v -> t.copy(clausePrimalInitialWork = v) },
        longTuningField("clause-primal-work-divisor", min = 1L) { t, v -> t.copy(clausePrimalWorkDivisor = v) },
        doubleTuningField("lp-branch-min-score", min = 0.0) { t, v -> t.copy(lpBranchMinScore = v) },
        intTuningField("lp-branch-scan-cap", min = 0) { t, v -> t.copy(lpBranchScanCap = v) },
        longTuningField("lb-tree-budget", min = 0L) { t, v -> t.copy(lbTreeBudget = v) },
        longTuningField("root-crash-work-limit", min = 1L) { t, v -> t.copy(rootCrashWorkLimit = v) },
        intTuningField("directional-history-max-depth", min = 0) { t, v -> t.copy(directionalHistoryMaxDepth = v) },
        intTuningField("directional-history-max-candidates", min = 0) { t, v ->
            t.copy(directionalHistoryMaxCandidates = v)
        },
        longTuningField("checked-history-work-share", min = 1L) { t, v -> t.copy(checkedHistoryWorkShare = v) },
        longTuningField("checked-history-min-work", min = 0L) { t, v -> t.copy(checkedHistoryMinWork = v) },
        longTuningField("checked-history-max-work", min = 0L) { t, v -> t.copy(checkedHistoryMaxWork = v) },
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
    ),
)

internal val LP_TUNING_SCHEMA: TuningSchema<LpTuning> = TuningSchema(
    engine = "lp",
    default = LpTuning.DEFAULT,
    fields = listOf(
        // lp.engine (43 keys)
        intTuningField("default-refactor-update-limit", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(defaultRefactorUpdateLimit = v))
        },
        doubleTuningField("refactor-relative-residual-tolerance", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(refactorRelativeResidualTolerance = v))
        },
        intTuningField("bland-stall-base", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(blandStallBase = v))
        },
        intTuningField("primal-value-refresh-interval", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(primalValueRefreshInterval = v))
        },
        intTuningField("primal-dual-refresh-interval", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(primalDualRefreshInterval = v))
        },
        intTuningField("dual-stall-threshold", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(dualStallThreshold = v))
        },
        intTuningField("dual-stall-relief", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(dualStallRelief = v))
        },
        intTuningField("theory-sample-limit", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(theorySampleLimit = v))
        },
        doubleTuningField("devex-weight-threshold", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(devexWeightThreshold = v))
        },
        doubleTuningField("dse-min-weight", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(dseMinWeight = v))
        },
        intTuningField("dse-min-adaptive-rows", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(dseMinAdaptiveRows = v))
        },
        doubleTuningField("dse-max-density", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(dseMaxDensity = v))
        },
        intTuningField("dse-dense-switch-count", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(dseDenseSwitchCount = v))
        },
        intTuningField("min-indexed-leaving-rows", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(minIndexedLeavingRows = v))
        },
        doubleTuningField("min-crash-pivot-ratio", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(minCrashPivotRatio = v))
        },
        doubleTuningField("artificial-bound-factor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(artificialBoundFactor = v))
        },
        doubleTuningField("artificial-bound-floor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(artificialBoundFloor = v))
        },
        doubleTuningField("artificial-bound-ceiling", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(artificialBoundCeiling = v))
        },
        doubleTuningField("artificial-bound-widening", min = 1.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(artificialBoundWidening = v))
        },
        intTuningField("max-artificial-widenings", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(maxArtificialWidenings = v))
        },
        intTuningField("perturbation-max-rounds", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(perturbationMaxRounds = v))
        },
        doubleTuningField("perturbation-base-scale", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(perturbationBaseScale = v))
        },
        doubleTuningField("perturbation-max-heal-ratio", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(perturbationMaxHealRatio = v))
        },
        doubleTuningField("exact-dual-budget-fraction", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(exactDualBudgetFraction = v))
        },
        intTuningField("cleanup-pivots", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(cleanupPivots = v))
        },
        intTuningField("exact-dual-first-attempt-bits", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(exactDualFirstAttemptBits = v))
        },
        intTuningField("exact-dual-precision-margin", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(exactDualPrecisionMargin = v))
        },
        intTuningField("exact-dual-min-gain-bits", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(exactDualMinGainBits = v))
        },
        intTuningField("exact-dual-stall-steps", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(exactDualStallSteps = v))
        },
        longTuningField("reconstruction-max-denominator", min = 1L) { t, v ->
            t.copy(engine = t.engine.copy(reconstructionMaxDenominator = v))
        },
        intTuningField("reconstruction-max-terms", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(reconstructionMaxTerms = v))
        },
        intTuningField("reconstruction-floor-bits", min = 1, max = 60) { t, v ->
            t.copy(engine = t.engine.copy(reconstructionFloorBits = v))
        },
        intTuningField("open-pivot-max-cells", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(openPivotMaxCells = v))
        },
        longTuningField("max-point-denominator", min = 1L) { t, v ->
            t.copy(engine = t.engine.copy(maxPointDenominator = v))
        },
        intTuningField("max-point-repairs", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(maxPointRepairs = v))
        },
        intTuningField("max-point-repair-candidates", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(maxPointRepairCandidates = v))
        },
        intTuningField("sparse-point-recovery-min-rows", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(sparsePointRecoveryMinRows = v))
        },
        intTuningField("default-dual-scale-bits", min = 0, max = MAX_DUAL_SCALE_BITS) { t, v ->
            t.copy(engine = t.engine.copy(defaultDualScaleBits = v))
        },
        intTuningField("max-exact-farkas-folds", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(maxExactFarkasFolds = v))
        },
        doubleTuningField("tableau-min-violation", min = 0.0, minInclusive = false) { t, v ->
            t.copy(engine = t.engine.copy(tableauMinViolation = v))
        },
        intTuningField("max-tableau-cut-divisors", min = 0) { t, v ->
            t.copy(engine = t.engine.copy(maxTableauCutDivisors = v))
        },
        longTuningField("max-component-deduction-cache-bytes", min = 0L) { t, v ->
            t.copy(engine = t.engine.copy(maxComponentDeductionCacheBytes = v))
        },
        intTuningField("max-unadmitted-component-owners", min = 1) { t, v ->
            t.copy(engine = t.engine.copy(maxUnadmittedComponentOwners = v))
        },
        // lp (15 keys)
        intTuningField("max-table-tuples", min = 0) { t, v -> t.copy(maxTableTuples = v) },
        intTuningField("max-nvalue-cells", min = 0) { t, v -> t.copy(maxNValueCells = v) },
        intTuningField("max-gcc-cells", min = 0) { t, v -> t.copy(maxGccCells = v) },
        intTuningField("max-regular-arcs", min = 0) { t, v -> t.copy(maxRegularArcs = v) },
        intTuningField("max-mdd-arcs", min = 0) { t, v -> t.copy(maxMddArcs = v) },
        intTuningField("max-element-choices", min = 0) { t, v -> t.copy(maxElementChoices = v) },
        intTuningField("obbt-max-side-solves", min = 0) { t, v -> t.copy(obbtMaxSideSolves = v) },
        intTuningField("obbt-max-lp-rows", min = 0) { t, v -> t.copy(obbtMaxLpRows = v) },
        intTuningField("obbt-neighborhood-rows", min = 1) { t, v -> t.copy(obbtNeighborhoodRows = v) },
        intTuningField("fbbt-max-passes", min = 0) { t, v -> t.copy(fbbtMaxPasses = v) },
        intTuningField("max-refutation-rounds", min = 0) { t, v -> t.copy(maxRefutationRounds = v) },
        intTuningField("max-refutation-eliminations", min = 0) { t, v -> t.copy(maxRefutationEliminations = v) },
        intTuningField("max-refutation-row-terms", min = 1) { t, v -> t.copy(maxRefutationRowTerms = v) },
        intTuningField("source-lp-default-max-operations", min = 0) { t, v ->
            t.copy(sourceLpDefaultMaxOperations = v)
        },
        longTuningField("source-lp-work-quantum", min = 1L) { t, v -> t.copy(sourceLpWorkQuantum = v) },
        // lp.bounding (43 keys)
        intTuningField("ladder-warmup", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(ladderWarmup = v))
        },
        intTuningField("ladder-window", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(ladderWindow = v))
        },
        intTuningField("ladder-reprobe-base", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(ladderReprobeBase = v))
        },
        intTuningField("ladder-reprobe-max", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(ladderReprobeMax = v))
        },
        intTuningField("ladder-cut-cost-weight", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(ladderCutCostWeight = v))
        },
        intTuningField("separator-gate-warmup", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(separatorGateWarmup = v))
        },
        intTuningField("separator-gate-window", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(separatorGateWindow = v))
        },
        intTuningField("separator-gate-reprobe-max", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(separatorGateReprobeMax = v))
        },
        intTuningField("min-query-preparation-nodes", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(minQueryPreparationNodesOverride = v))
        },
        intTuningField("max-query-delay", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(maxQueryDelayOverride = v))
        },
        longTuningField("min-node-work-ops", min = 1L) { t, v ->
            t.copy(bounding = t.bounding.copy(minNodeWorkOps = v))
        },
        longTuningField("max-node-work-ops", min = 1L) { t, v ->
            t.copy(bounding = t.bounding.copy(maxNodeWorkOps = v))
        },
        longTuningField("initial-node-work-ops", min = 1L) { t, v ->
            t.copy(bounding = t.bounding.copy(initialNodeWorkOps = v))
        },
        longTuningField("size-budget-extent-factor", min = 1L) { t, v ->
            t.copy(bounding = t.bounding.copy(sizeBudgetExtentFactor = v))
        },
        doubleTuningField("work-budget-degenerate-share", min = 0.0, max = 1.0) { t, v ->
            t.copy(bounding = t.bounding.copy(workBudgetDegenerateShare = v))
        },
        intTuningField("work-budget-shrink-scale", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(workBudgetShrinkScale = v))
        },
        intTuningField("gated-update-limit", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(gatedUpdateLimit = v))
        },
        longTuningField("sparse-lp-max-work", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(sparseLpMaxWork = v))
        },
        longTuningField("sparse-lp-max-factor-entries", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(sparseLpMaxFactorEntries = v))
        },
        longTuningField("sparse-lp-max-factor-work", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(sparseLpMaxFactorWork = v))
        },
        longTuningField("sparse-lp-max-preparation-work", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(sparseLpMaxPreparationWork = v))
        },
        longTuningField("root-primal-guidance-bytes", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(rootPrimalGuidanceBytes = v))
        },
        longTuningField("root-progress-check-work", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(rootProgressCheckWork = v))
        },
        intTuningField("gomory-cuts-per-round", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(gomoryCutsPerRound = v))
        },
        intTuningField("cut-pool-rounds", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(cutPoolRounds = v))
        },
        intTuningField("search-cut-rounds", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(searchCutRounds = v))
        },
        intTuningField("min-row-generation-batch", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(minRowGenerationBatch = v))
        },
        longTuningField("max-proof-row-bytes", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(maxProofRowBytes = v))
        },
        intTuningField("lp-nogood-pool-default-cap", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(lpNogoodPoolDefaultCap = v))
        },
        intTuningField("shave-max-iters", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(shaveMaxIters = v))
        },
        intTuningField("obbt-max-vars", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(obbtMaxVars = v))
        },
        longTuningField("lp-harvest-max-relaxation-cost", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(lpHarvestMaxRelaxationCost = v))
        },
        longTuningField("min-component-cells", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(minComponentCells = v))
        },
        longTuningField("max-component-bytes", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(maxComponentBytes = v))
        },
        intTuningField("max-reuse-components", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(maxReuseComponents = v))
        },
        longTuningField("max-component-preparation-work", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(maxComponentPreparationWork = v))
        },
        intTuningField("component-ladder-window", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(componentLadderWindow = v))
        },
        intTuningField("component-checks-per-offer", min = 1) { t, v ->
            t.copy(bounding = t.bounding.copy(componentChecksPerOffer = v))
        },
        longTuningField("component-restoration-work-per-check", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(componentRestorationWorkPerCheck = v))
        },
        longTuningField("component-refutation-margin", min = 0L) { t, v ->
            t.copy(bounding = t.bounding.copy(componentRefutationMargin = v))
        },
        longTuningField("min-proof-parent-cells", min = 1L) { t, v ->
            t.copy(bounding = t.bounding.copy(minProofParentCells = v))
        },
        intTuningField("max-proof-components", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(maxProofComponents = v))
        },
        intTuningField("max-proof-dimension", min = 0) { t, v ->
            t.copy(bounding = t.bounding.copy(maxProofDimension = v))
        },
        // lp.cut (34 keys)
        intTuningField("cut-pool-max-cuts", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(cutPoolMaxCuts = v))
        },
        longTuningField("cut-pool-max-preparation-units", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(cutPoolMaxPreparationUnits = v))
        },
        doubleTuningField("cut-pool-min-orthogonality", min = 0.0, max = 1.0) { t, v ->
            t.copy(cut = t.cut.copy(cutPoolMinOrthogonality = v))
        },
        doubleTuningField("cut-activity-decay", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(cut = t.cut.copy(cutActivityDecay = v))
        },
        intTuningField("cut-pool-max-consecutive-inactive", min = 1) { t, v ->
            t.copy(cut = t.cut.copy(cutPoolMaxConsecutiveInactive = v))
        },
        intTuningField("max-aggregation-rows", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxAggregationRows = v))
        },
        intTuningField("max-aggregation-cuts", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxAggregationCuts = v))
        },
        intTuningField("max-assignment-values", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxAssignmentValues = v))
        },
        intTuningField("max-circuit-cuts", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxCircuitCuts = v))
        },
        intTuningField("max-gcc-vars", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxGccVars = v))
        },
        intTuningField("max-gcc-values", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxGccValues = v))
        },
        intTuningField("max-implied-bound-candidates", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxImpliedBoundCandidates = v))
        },
        longTuningField("max-cover-lift-capacity", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(maxCoverLiftCapacity = v))
        },
        longTuningField("separator-work-limit", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(separatorWorkLimit = v))
        },
        doubleTuningField("model-cut-max-cosine", min = 0.0, max = 1.0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxCosine = v))
        },
        intTuningField("model-cut-max-mir-rows", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxMirRows = v))
        },
        intTuningField("model-cut-max-row-width", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxRowWidth = v))
        },
        intTuningField("model-cut-max-pair-rows", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxPairRows = v))
        },
        intTuningField("model-cut-max-divisors-per-row", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxDivisorsPerRow = v))
        },
        intTuningField("model-cut-max-candidates", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxCandidates = v))
        },
        intTuningField("model-cut-max-cuts", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxCuts = v))
        },
        longTuningField("model-cut-work-limit", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(modelCutWorkLimit = v))
        },
        longTuningField("model-cut-max-int-coeff", min = 1L) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxIntCoeff = v))
        },
        longTuningField("model-cut-max-int-rhs", min = 1L) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxIntRhs = v))
        },
        intTuningField("model-cut-max-exact-bits", min = 1) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMaxExactBits = v))
        },
        intTuningField("default-root-cut-rounds", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(defaultRootCutRounds = v))
        },
        intTuningField("max-root-cuts-per-round", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxRootCutsPerRound = v))
        },
        intTuningField("max-root-cuts", min = 0) { t, v ->
            t.copy(cut = t.cut.copy(maxRootCuts = v))
        },
        longTuningField("root-cut-work-limit", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(rootCutWorkLimit = v))
        },
        longTuningField("root-cut-round-work-limit", min = 0L) { t, v ->
            t.copy(cut = t.cut.copy(rootCutRoundWorkLimit = v))
        },
        doubleTuningField("min-cut-efficacy", min = 0.0) { t, v ->
            t.copy(cut = t.cut.copy(minCutEfficacy = v))
        },
        doubleTuningField("cut-tailing-off-relative", min = 0.0) { t, v ->
            t.copy(cut = t.cut.copy(cutTailingOffRelative = v))
        },
        doubleTuningField(
            "model-cut-min-fractional-part",
            min = 0.0,
            max = 0.5,
            minInclusive = false,
            maxInclusive = false,
        ) { t, v ->
            t.copy(cut = t.cut.copy(modelCutMinFractionalPart = v))
        },
        doubleTuningField("scheduling-completion-min-gap", min = 0.0) { t, v ->
            t.copy(cut = t.cut.copy(schedulingCompletionMinGap = v))
        },
        // lp.relaxation (10 keys)
        intTuningField("max-circuit-arcs", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxCircuitArcs = v))
        },
        intTuningField("max-rlt-row", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxRltRow = v))
        },
        intTuningField("max-rlt-columns", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxRltColumns = v))
        },
        intTuningField("max-ti-horizon", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxTiHorizon = v))
        },
        intTuningField("max-ti-cols", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxTiCols = v))
        },
        intTuningField("max-cumulative-row-tasks", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxCumulativeRowTasks = v))
        },
        intTuningField("min-makespan-cover", min = 1) { t, v ->
            t.copy(relaxation = t.relaxation.copy(minMakespanCover = v))
        },
        intTuningField("max-makespan-vars", min = 0) { t, v ->
            t.copy(relaxation = t.relaxation.copy(maxMakespanVars = v))
        },
        longTuningField("makespan-link-rounds", min = 0L) { t, v ->
            t.copy(relaxation = t.relaxation.copy(makespanLinkRounds = v))
        },
        longTuningField("cut-column-layout-max-units", min = 0L) { t, v ->
            t.copy(relaxation = t.relaxation.copy(cutColumnLayoutMaxUnits = v))
        },
    ),
)

// Immutable bundle of per-engine tuning structs parsed once from internal `--tune` overrides.
internal data class EngineTuning(
    val bnb: BnbTuning = BnbTuning.DEFAULT,
    val presolve: PresolveTuning = PresolveTuning.DEFAULT,
    val localSearch: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    val backtrack: BacktrackTuning = BacktrackTuning.DEFAULT,
    val lp: LpTuning = LpTuning.DEFAULT,
) {
    val lpEngine: LpEngineTuning get() = lp.engine

    val isDefault: Boolean get() = this == DEFAULT

    companion object {
        val DEFAULT: EngineTuning = EngineTuning()

        internal val engines: Set<String> = setOf(
            BNB_TUNING_SCHEMA.engine,
            PRESOLVE_TUNING_SCHEMA.engine,
            LOCALSEARCH_TUNING_SCHEMA.engine,
            BACKTRACK_TUNING_SCHEMA.engine,
            LP_TUNING_SCHEMA.engine,
        )

        fun parse(overrides: List<String>): EngineTuning {
            if (overrides.isEmpty()) return DEFAULT
            val seen = HashSet<String>(overrides.size * 2)
            var bnb = BnbTuning.DEFAULT
            var presolve = PresolveTuning.DEFAULT
            var localSearch = LocalSearchTuning.DEFAULT
            var backtrack = BacktrackTuning.DEFAULT
            var lp = LpTuning.DEFAULT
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
                when (engine) {
                    BNB_TUNING_SCHEMA.engine -> bnb = BNB_TUNING_SCHEMA.apply(bnb, key, value)
                    PRESOLVE_TUNING_SCHEMA.engine -> presolve = PRESOLVE_TUNING_SCHEMA.apply(presolve, key, value)
                    LOCALSEARCH_TUNING_SCHEMA.engine ->
                        localSearch = LOCALSEARCH_TUNING_SCHEMA.apply(localSearch, key, value)
                    BACKTRACK_TUNING_SCHEMA.engine ->
                        backtrack = BACKTRACK_TUNING_SCHEMA.apply(backtrack, key, value)
                    LP_TUNING_SCHEMA.engine -> lp = LP_TUNING_SCHEMA.apply(lp, key, value)
                    else -> pipelineConfigError(
                        "unknown tuning engine `$engine`; valid engines: ${engines.sorted().joinToString()}",
                    )
                }
            }
            validateLp(lp)
            return EngineTuning(
                bnb = bnb,
                presolve = presolve,
                localSearch = localSearch,
                backtrack = backtrack,
                lp = lp,
            )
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
            if (lp.bounding.separatorGateReprobeMax < lp.bounding.ladderReprobeBase) {
                pipelineConfigError(
                    "tuning `lp.separator-gate-reprobe-max` (${lp.bounding.separatorGateReprobeMax}) must be >= " +
                        "`lp.ladder-reprobe-base` (${lp.bounding.ladderReprobeBase})",
                )
            }
            if (lp.bounding.maxQueryDelay < lp.bounding.ladderWarmup) {
                pipelineConfigError(
                    "tuning `lp.max-query-delay` (${lp.bounding.maxQueryDelay}) must be >= " +
                        "`lp.ladder-warmup` (${lp.bounding.ladderWarmup})",
                )
            }
            if (lp.cut.maxRootCutsPerRound > lp.cut.maxRootCuts) {
                pipelineConfigError(
                    "tuning `lp.max-root-cuts-per-round` (${lp.cut.maxRootCutsPerRound}) must be <= " +
                        "`lp.max-root-cuts` (${lp.cut.maxRootCuts})",
                )
            }
            if (lp.cut.rootCutRoundWorkLimit > lp.cut.rootCutWorkLimit) {
                pipelineConfigError(
                    "tuning `lp.root-cut-round-work-limit` (${lp.cut.rootCutRoundWorkLimit}) must be <= " +
                        "`lp.root-cut-work-limit` (${lp.cut.rootCutWorkLimit})",
                )
            }
        }
    }
}
