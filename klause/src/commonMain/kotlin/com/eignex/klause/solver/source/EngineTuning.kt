package com.eignex.klause.solver.source

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.LocalSearchTuning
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
        longTuningField("max-retained-coverage-bytes", min = 1L) { t, v -> t.copy(maxRetainedCoverageBytes = v) },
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
        longTuningField("max-pre-probing-lp-work", min = 0L) { t, v -> t.copy(maxPreProbingLpWork = v) },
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
        longTuningField("integer-probe-max-work", min = 0L) { t, v -> t.copy(integerProbeMaxWork = v) },
        intTuningField("probe-pass-max-candidates", min = 0) { t, v -> t.copy(probePassMaxCandidates = v) },
        intTuningField("implication-graph-max-candidates", min = 0) { t, v ->
            t.copy(implicationGraphMaxCandidates = v)
        },
        longTuningField("probe-source-work-weight", min = 1L) { t, v -> t.copy(probeSourceWorkWeight = v) },
        longTuningField("probe-source-visits-per-row", min = 1L) { t, v -> t.copy(probeSourceVisitsPerRow = v) },
        doubleTuningField("probe-real-min-abs", min = 0.0) { t, v -> t.copy(probeRealMinAbs = v) },
        doubleTuningField("probe-real-min-rel", min = 0.0) { t, v -> t.copy(probeRealMinRel = v) },
        longTuningField("implication-graph-work-weight", min = 1L) { t, v -> t.copy(implicationGraphWorkWeight = v) },
        intTuningField("bce-attempt-visit-cap", min = 1) { t, v -> t.copy(bceAttemptVisitCap = v) },
        intTuningField("bce-occurrence-cap", min = 0) { t, v -> t.copy(bceOccurrenceCap = v) },
        longTuningField("bce-work-weight", min = 1L) { t, v -> t.copy(bceWorkWeight = v) },
        intTuningField("bve-resolvent-product-cap", min = 0) { t, v -> t.copy(bveResolventProductCap = v) },
        intTuningField("bve-resolvent-width-cap", min = 0) { t, v -> t.copy(bveResolventWidthCap = v) },
        intTuningField("bve-pivot-work-cap", min = 1) { t, v -> t.copy(bvePivotWorkCap = v) },
        longTuningField("bve-work-weight", min = 1L) { t, v -> t.copy(bveWorkWeight = v) },
        intTuningField("clause-subsumption-max-width", min = 0) { t, v -> t.copy(clauseSubsumptionMaxWidth = v) },
        longTuningField("clause-subsumption-max-work", min = 0L) { t, v -> t.copy(clauseSubsumptionMaxWork = v) },
        longTuningField("clause-subsumption-default-candidates", min = 0L) { t, v ->
            t.copy(clauseSubsumptionDefaultCandidates = v)
        },
        longTuningField("clause-subsumption-default-literals", min = 0L) { t, v ->
            t.copy(clauseSubsumptionDefaultLiterals = v)
        },
        longTuningField("xor-elimination-work-cap", min = 0L) { t, v -> t.copy(xorEliminationWorkCap = v) },
        longTuningField("amo-match-work-weight", min = 1L) { t, v -> t.copy(amoMatchWorkWeight = v) },
        longTuningField("amo-index-work-per-literal", min = 1L) { t, v -> t.copy(amoIndexWorkPerLiteral = v) },
        longTuningField("amo-footprint-work-per-literal", min = 1L) { t, v ->
            t.copy(amoFootprintWorkPerLiteral = v)
        },
        longTuningField("amo-collect-work-per-slot", min = 1L) { t, v -> t.copy(amoCollectWorkPerSlot = v) },
        longTuningField("dominance-safety-visit-work", min = 1L) { t, v -> t.copy(dominanceSafetyVisitWork = v) },
        longTuningField("cover-dominance-max-index-work", min = 0L) { t, v ->
            t.copy(coverDominanceMaxIndexWork = v)
        },
        longTuningField("cover-dominance-max-compare-work", min = 0L) { t, v ->
            t.copy(coverDominanceMaxCompareWork = v)
        },
        longTuningField("cover-dominance-compare-work-per-entry", min = 1L) { t, v ->
            t.copy(coverDominanceCompareWorkPerEntry = v)
        },
        longTuningField("symmetry-key-work-weight", min = 1L) { t, v -> t.copy(symmetryKeyWorkWeight = v) },
        intTuningField("symmetry-max-verified-group", min = 0) { t, v -> t.copy(symmetryMaxVerifiedGroup = v) },
        longTuningField("symmetry-generator-round-cost-budget", min = 0L) { t, v ->
            t.copy(symmetryGeneratorRoundCostBudget = v)
        },
        intTuningField("symmetry-generator-work-budget", min = 0) { t, v ->
            t.copy(symmetryGeneratorWorkBudget = v)
        },
        longTuningField("value-orbit-scan-budget", min = 0L) { t, v -> t.copy(valueOrbitScanBudget = v) },
        longTuningField("value-segment-boundary-cap", min = 0L) { t, v -> t.copy(valueSegmentBoundaryCap = v) },
        longTuningField("value-orbit-key-budget", min = 0L) { t, v -> t.copy(valueOrbitKeyBudget = v) },
        intTuningField("residue-domain-span-cap", min = 0) { t, v -> t.copy(residueDomainSpanCap = v) },
        intTuningField("affine-wide-fill-in", min = 0) { t, v -> t.copy(affineWideFillIn = v) },
        intTuningField("fold-absorb-cap", min = 0) { t, v -> t.copy(foldAbsorbCap = v) },
        longTuningField("affine-fill-in-budget", min = 0L) { t, v -> t.copy(affineFillInBudget = v) },
        intTuningField("affine-scan-abort", min = 0) { t, v -> t.copy(affineScanAbort = v) },
        intTuningField("affine-default-max-factors", min = 0) { t, v -> t.copy(affineDefaultMaxFactors = v) },
        longTuningField("affine-work-weight", min = 1L) { t, v -> t.copy(affineWorkWeight = v) },
        intTuningField("dependent-equalities-max-row-entries", min = 1) { t, v ->
            t.copy(dependentEqualitiesMaxRowEntries = v)
        },
        intTuningField("dependent-equalities-max-total-entries", min = 1) { t, v ->
            t.copy(dependentEqualitiesMaxTotalEntries = v)
        },
        intTuningField("dependent-equalities-max-bits", min = 1) { t, v -> t.copy(dependentEqualitiesMaxBits = v) },
        longTuningField("equality-row-read-work-weight", min = 1L) { t, v -> t.copy(equalityRowReadWorkWeight = v) },
        longTuningField("sub-sum-max-scan-work", min = 0L) { t, v -> t.copy(subSumMaxScanWork = v) },
        longTuningField("sub-sum-scan-work-per-term", min = 1L) { t, v -> t.copy(subSumScanWorkPerTerm = v) },
        intTuningField("sub-sum-max-sparse-width", min = 0) { t, v -> t.copy(subSumMaxSparseWidth = v) },
        intTuningField("sub-sum-max-ratios", min = 1) { t, v -> t.copy(subSumMaxRatios = v) },
        longTuningField("sub-sum-max-scale", min = 1L) { t, v -> t.copy(subSumMaxScale = v) },
        longTuningField("sub-sum-sparse-work-per-term", min = 1L) { t, v -> t.copy(subSumSparseWorkPerTerm = v) },
        longTuningField("projection-work-weight", min = 1L) { t, v -> t.copy(projectionWorkWeight = v) },
        longTuningField("structural-work-weight", min = 1L) { t, v -> t.copy(structuralWorkWeight = v) },
        longTuningField("comparison-fold-work-weight", min = 1L) { t, v -> t.copy(comparisonFoldWorkWeight = v) },
        longTuningField("duplicate-columns-work-weight", min = 1L) { t, v -> t.copy(duplicateColumnsWorkWeight = v) },
        longTuningField("compact-expansion-work-weight", min = 1L) { t, v -> t.copy(compactExpansionWorkWeight = v) },
        intTuningField("max-expanded-bins", min = 0) { t, v -> t.copy(maxExpandedBins = v) },
        longTuningField("complement-expand-cap", min = 0L) { t, v -> t.copy(complementExpandCap = v) },
        longTuningField("dense-regular-cap", min = 0L) { t, v -> t.copy(denseRegularCap = v) },
        longTuningField("reified-expansion-work-weight", min = 1L) { t, v -> t.copy(reifiedExpansionWorkWeight = v) },
        intTuningField("subset-width-cap", min = 0) { t, v -> t.copy(subsetWidthCap = v) },
        intTuningField("subset-visit-cap", min = 1) { t, v -> t.copy(subsetVisitCap = v) },
        intTuningField("subset-pair-cap", min = 0) { t, v -> t.copy(subsetPairCap = v) },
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
        longTuningField("clause-primal-time-divisor", min = 1L) { t, v -> t.copy(clausePrimalTimeDivisor = v) },
        longTuningField("clause-primal-active-millis", min = 0L) { t, v -> t.copy(clausePrimalActiveMillis = v) },
        longTuningField("clause-primal-default-call-millis", min = 0L) { t, v ->
            t.copy(clausePrimalDefaultCallMillis = v)
        },
        longTuningField("clause-primal-polishing-budget-millis", min = 0L) { t, v ->
            t.copy(clausePrimalPolishingBudgetMillis = v)
        },
        intTuningField("clause-primal-max-cost-variables", min = 0) { t, v ->
            t.copy(clausePrimalMaxCostVariables = v)
        },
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

internal val LP_ENGINE_TUNING_SCHEMA: TuningSchema<LpEngineTuning> = TuningSchema(
    engine = "lp",
    default = LpEngineTuning.DEFAULT,
    fields = listOf(
        intTuningField("max-simplex-restarts", min = 0) { t, v -> t.copy(maxSimplexRestarts = v) },
        intTuningField("default-refactor-update-limit", min = 1) { t, v -> t.copy(defaultRefactorUpdateLimit = v) },
        doubleTuningField("refactor-relative-residual-tolerance", min = 0.0, minInclusive = false) { t, v ->
            t.copy(refactorRelativeResidualTolerance = v)
        },
        intTuningField("bland-stall-base", min = 0) { t, v -> t.copy(blandStallBase = v) },
        intTuningField("primal-value-refresh-interval", min = 1) { t, v -> t.copy(primalValueRefreshInterval = v) },
        intTuningField("primal-dual-refresh-interval", min = 1) { t, v -> t.copy(primalDualRefreshInterval = v) },
        intTuningField("dual-stall-threshold", min = 1) { t, v -> t.copy(dualStallThreshold = v) },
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
        doubleTuningField("min-crash-pivot-ratio", min = 0.0, max = 1.0, minInclusive = false) { t, v ->
            t.copy(minCrashPivotRatio = v)
        },
        doubleTuningField("artificial-bound-factor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(artificialBoundFactor = v)
        },
        doubleTuningField("artificial-bound-floor", min = 0.0, minInclusive = false) { t, v ->
            t.copy(artificialBoundFloor = v)
        },
        doubleTuningField("artificial-bound-ceiling", min = 0.0, minInclusive = false) { t, v ->
            t.copy(artificialBoundCeiling = v)
        },
        doubleTuningField("artificial-bound-widening", min = 1.0, minInclusive = false) { t, v ->
            t.copy(artificialBoundWidening = v)
        },
        intTuningField("max-artificial-widenings", min = 0) { t, v -> t.copy(maxArtificialWidenings = v) },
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
        longTuningField("reconstruction-max-denominator", min = 1L) { t, v ->
            t.copy(reconstructionMaxDenominator = v)
        },
        intTuningField("reconstruction-max-terms", min = 1) { t, v -> t.copy(reconstructionMaxTerms = v) },
        intTuningField("reconstruction-floor-bits", min = 1, max = 60) { t, v -> t.copy(reconstructionFloorBits = v) },
        intTuningField("open-pivot-max-cells", min = 0) { t, v -> t.copy(openPivotMaxCells = v) },
        longTuningField("max-point-denominator", min = 1L) { t, v -> t.copy(maxPointDenominator = v) },
        intTuningField("max-point-repairs", min = 0) { t, v -> t.copy(maxPointRepairs = v) },
        intTuningField("max-point-repair-candidates", min = 0) { t, v -> t.copy(maxPointRepairCandidates = v) },
        intTuningField("sparse-point-recovery-min-rows", min = 0) { t, v -> t.copy(sparsePointRecoveryMinRows = v) },
        intTuningField("default-dual-scale-bits", min = 0, max = MAX_DUAL_SCALE_BITS) { t, v ->
            t.copy(defaultDualScaleBits = v)
        },
        intTuningField("max-exact-farkas-folds", min = 0) { t, v -> t.copy(maxExactFarkasFolds = v) },
        intTuningField("max-integral-objective-rows", min = 0) { t, v -> t.copy(maxIntegralObjectiveRows = v) },
        longTuningField("mixed-certificate-max-work", min = 0L) { t, v -> t.copy(mixedCertificateMaxWork = v) },
        longTuningField("mixed-certificate-max-allocation", min = 0L) { t, v ->
            t.copy(mixedCertificateMaxAllocation = v)
        },
        intTuningField("mixed-certificate-max-scalar-bits", min = 1) { t, v ->
            t.copy(mixedCertificateMaxScalarBits = v)
        },
        intTuningField("mixed-endpoint-max-repairs", min = 0) { t, v -> t.copy(mixedEndpointMaxRepairs = v) },
        doubleTuningField("tableau-min-violation", min = 0.0, minInclusive = false) { t, v ->
            t.copy(tableauMinViolation = v)
        },
        intTuningField("max-tableau-cut-divisors", min = 0) { t, v -> t.copy(maxTableauCutDivisors = v) },
        longTuningField("max-component-deduction-cache-bytes", min = 0L) { t, v ->
            t.copy(maxComponentDeductionCacheBytes = v)
        },
        intTuningField("max-unadmitted-component-owners", min = 1) { t, v ->
            t.copy(maxUnadmittedComponentOwners = v)
        },
    ),
)

// Immutable bundle of per-engine tuning structs parsed once from internal `--tune` overrides.
internal data class EngineTuning(
    val bnb: BnbTuning = BnbTuning.DEFAULT,
    val presolve: PresolveTuning = PresolveTuning.DEFAULT,
    val localSearch: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    val backtrack: BacktrackTuning = BacktrackTuning.DEFAULT,
    val lpEngine: LpEngineTuning = LpEngineTuning.DEFAULT,
) {
    val isDefault: Boolean get() = this == DEFAULT

    companion object {
        val DEFAULT: EngineTuning = EngineTuning()

        internal val engines: Set<String> = setOf(
            BNB_TUNING_SCHEMA.engine,
            PRESOLVE_TUNING_SCHEMA.engine,
            LOCALSEARCH_TUNING_SCHEMA.engine,
            BACKTRACK_TUNING_SCHEMA.engine,
            LP_ENGINE_TUNING_SCHEMA.engine,
        )

        fun parse(overrides: List<String>): EngineTuning {
            if (overrides.isEmpty()) return DEFAULT
            val seen = HashSet<String>(overrides.size * 2)
            var bnb = BnbTuning.DEFAULT
            var presolve = PresolveTuning.DEFAULT
            var localSearch = LocalSearchTuning.DEFAULT
            var backtrack = BacktrackTuning.DEFAULT
            var lpEngine = LpEngineTuning.DEFAULT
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
                    LP_ENGINE_TUNING_SCHEMA.engine ->
                        lpEngine = LP_ENGINE_TUNING_SCHEMA.apply(lpEngine, key, value)
                    else -> pipelineConfigError(
                        "unknown tuning engine `$engine`; valid engines: ${engines.sorted().joinToString()}",
                    )
                }
            }
            if (lpEngine.artificialBoundCeiling < lpEngine.artificialBoundFloor) {
                pipelineConfigError(
                    "tuning `lp.artificial-bound-ceiling` (${lpEngine.artificialBoundCeiling}) must be >= " +
                        "`lp.artificial-bound-floor` (${lpEngine.artificialBoundFloor})",
                )
            }
            return EngineTuning(
                bnb = bnb,
                presolve = presolve,
                localSearch = localSearch,
                backtrack = backtrack,
                lpEngine = lpEngine,
            )
        }
    }
}
