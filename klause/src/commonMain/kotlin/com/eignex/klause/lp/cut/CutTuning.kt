package com.eignex.klause.lp.cut

// Every tuning constant of cut separation and the cut pool that is not a float margin, in one place so that each can
// be read against the others. The float margins are in `CutMargins.kt`.

// Work-flush batch for clique and scheduling-completion separators.
internal const val SEPARATOR_POLL_BATCH: Long = 256L

// Splits a total cut-separation work budget evenly across [rounds] rounds, keeping at least 1 op when totalWork > 0.
internal fun perRoundCutWorkLimit(totalWork: Long, rounds: Int): Long = when {
    totalWork <= 0L -> 0L
    rounds <= 1 -> totalWork
    else -> (totalWork / rounds).coerceAtLeast(1L)
}

// Immutable heuristic tuning constants for cut separation and the cut pool. Defaults match historical behavior.
internal data class CutTuning(
    // Cut pool. Exceeding cutPoolMaxCuts declines or evicts lowest-activity cuts; exceeding preparation units skips
    // layout/source caching and remaps uncached; cuts nearly parallel below orthogonality are skipped during selection;
    // cuts slack for cutPoolMaxConsecutiveInactive observations are retired (re-separable later).
    val cutPoolMaxCuts: Int = 2048,
    val cutPoolMaxPreparationUnits: Long = 262_144L,
    val cutPoolMinOrthogonality: Double = 0.05,
    val cutActivityDecay: Double = 0.8,
    val cutPoolMaxConsecutiveInactive: Int = 100,

    // Aggregation MIR. The row cap bounds the `O(rows²)` pair sweep (extra rows are not aggregated); the cut cap ends
    // emission for this round (later rounds can separate more).
    val maxAggregationRows: Int = 48,
    val maxAggregationCuts: Int = 16,

    // Separators over global constraints: exceeding value/variable caps skips that cut family (CP stays complete);
    // exceeding maxCircuitCuts ends subtour emission for this round.
    val maxAssignmentValues: Int = 512,
    val maxCircuitCuts: Int = 64,
    val maxGccVars: Int = 4096,
    val maxGccValues: Int = 512,

    // Variables probed when building the cached implication graph; unprobed variables yield no implied-bound cuts.
    val maxImpliedBoundCandidates: Int = 512,

    // Largest knapsack capacity the lifting DP of a cover runs on; larger covers emit unlifted minimal cover cuts.
    val maxCoverLiftCapacity: Long = 4096L,

    // Model cuts: separation and selection. Near-parallel cuts above derived `modelCutMaxCosine` (`1 -
    // cutPoolMinOrthogonality`) are skipped; rows wider than max row width are skipped; exceeding row, pair, divisor,
    // candidate, cut, or derived work caps stops that loop for the current call and returns cuts found so far.
    val modelCutMaxMirRows: Int = 512,
    val modelCutMaxRowWidth: Int = 128,
    val modelCutMaxPairRows: Int = 64,
    val modelCutMaxDivisorsPerRow: Int = 4,
    val modelCutMaxCandidates: Int = 64,
    val modelCutMaxCuts: Int = 16,

    // Model cuts: rows or intermediates exceeding integer coefficient, RHS, or exact bit-width caps skip that cut
    // candidate while keeping the base relaxation sound.
    val modelCutMaxIntCoeff: Long = 1_000_000_000L,
    val modelCutMaxIntRhs: Long = 1_000_000_000_000L,
    val modelCutMaxExactBits: Int = 128,

    // Root cut rounds: shared by root cut harvesting and `separateRootCuts`. Per-round cut and derived work caps end
    // one round; total rounds, total cuts, and total work caps finish root cut harvesting and proceed to search.
    val defaultRootCutRounds: Int = 6,
    val maxRootCutsPerRound: Int = 24,
    val maxRootCuts: Int = 128,
    val rootCutWorkLimit: Long = 2_000_000L,

    // Boolean Quadric Polytope (BQP) odd-cycle separation: caps Dijkstra source vertices per separation pass;
    // exceeding skips remaining sources and returns the violated triangles and odd cycles already found.
    val bqpMaxOddCycleSources: Int = 64,

    // Reformulation-Linearization Technique (RLT) separation: caps rows scanned (ordered tightest-first), row width
    // (wider rows are skipped to keep RLT cuts sparse), and multiplier variables tested per row; exceeding any cap
    // stops that loop for the current round and returns cuts already found.
    val rltMaxRows: Int = 256,
    val rltMaxRowWidth: Int = 64,
    val rltMaxMultipliersPerRow: Int = 32,

    // Measured cut separation float margins; defaults live in `CutMargins.kt`.
    val minCutEfficacy: Double = DEFAULT_MIN_CUT_EFFICACY,
    val cutTailingOffRelative: Double = DEFAULT_CUT_TAILING_OFF_RELATIVE,
    val modelCutMinFractionalPart: Double = DEFAULT_MODEL_CUT_MIN_FRACTIONAL_PART,
    val schedulingCompletionMinGap: Double = DEFAULT_SCHEDULING_COMPLETION_MIN_GAP,
) {
    // Cosine ceiling equivalent to `cutPoolMinOrthogonality` (`1.0 - 0.05 = 0.95` at defaults).
    val modelCutMaxCosine: Double get() = 1.0 - cutPoolMinOrthogonality

    // Per-round share of `rootCutWorkLimit` (`333_333` at defaults); also bounds direct `ModelCutSeparator` calls.
    val rootCutRoundWorkLimit: Long get() = perRoundCutWorkLimit(rootCutWorkLimit, defaultRootCutRounds)

    val modelCutWorkLimit: Long get() = rootCutRoundWorkLimit

    // Fallback per-call work limit for clique and scheduling-completion separators when no LP root/node work budget is
    // supplied (`1_000_000` at defaults).
    val separatorWorkLimit: Long
        get() = if (rootCutWorkLimit > 0L) (rootCutWorkLimit / 2L).coerceAtLeast(1L) else 0L

    init {
        require(cutPoolMaxCuts >= 0) { "cutPoolMaxCuts must be >= 0" }
        require(cutPoolMaxPreparationUnits >= 0L) { "cutPoolMaxPreparationUnits must be >= 0" }
        require(cutPoolMinOrthogonality.isFinite() && cutPoolMinOrthogonality in 0.0..1.0) {
            "cutPoolMinOrthogonality must be in [0, 1]"
        }
        require(cutActivityDecay.isFinite() && cutActivityDecay > 0.0 && cutActivityDecay <= 1.0) {
            "cutActivityDecay must be in (0, 1]"
        }
        require(cutPoolMaxConsecutiveInactive >= 1) { "cutPoolMaxConsecutiveInactive must be >= 1" }
        require(maxAggregationRows >= 0) { "maxAggregationRows must be >= 0" }
        require(maxAggregationCuts >= 0) { "maxAggregationCuts must be >= 0" }
        require(maxAssignmentValues >= 0) { "maxAssignmentValues must be >= 0" }
        require(maxCircuitCuts >= 0) { "maxCircuitCuts must be >= 0" }
        require(maxGccVars >= 0) { "maxGccVars must be >= 0" }
        require(maxGccValues >= 0) { "maxGccValues must be >= 0" }
        require(maxImpliedBoundCandidates >= 0) { "maxImpliedBoundCandidates must be >= 0" }
        require(maxCoverLiftCapacity >= 0L) { "maxCoverLiftCapacity must be >= 0" }
        require(modelCutMaxMirRows >= 0) { "modelCutMaxMirRows must be >= 0" }
        require(modelCutMaxRowWidth >= 0) { "modelCutMaxRowWidth must be >= 0" }
        require(modelCutMaxPairRows >= 0) { "modelCutMaxPairRows must be >= 0" }
        require(modelCutMaxDivisorsPerRow >= 0) { "modelCutMaxDivisorsPerRow must be >= 0" }
        require(modelCutMaxCandidates >= 0) { "modelCutMaxCandidates must be >= 0" }
        require(modelCutMaxCuts >= 0) { "modelCutMaxCuts must be >= 0" }
        require(modelCutMaxIntCoeff >= 1L) { "modelCutMaxIntCoeff must be >= 1" }
        require(modelCutMaxIntRhs >= 1L) { "modelCutMaxIntRhs must be >= 1" }
        require(modelCutMaxExactBits >= 1) { "modelCutMaxExactBits must be >= 1" }
        require(defaultRootCutRounds >= 0) { "defaultRootCutRounds must be >= 0" }
        require(maxRootCutsPerRound >= 0) { "maxRootCutsPerRound must be >= 0" }
        require(maxRootCuts >= 0) { "maxRootCuts must be >= 0" }
        require(rootCutWorkLimit >= 0L) { "rootCutWorkLimit must be >= 0" }
        require(bqpMaxOddCycleSources >= 0) { "bqpMaxOddCycleSources must be >= 0" }
        require(rltMaxRows >= 0) { "rltMaxRows must be >= 0" }
        require(rltMaxRowWidth >= 0) { "rltMaxRowWidth must be >= 0" }
        require(rltMaxMultipliersPerRow >= 0) { "rltMaxMultipliersPerRow must be >= 0" }
        require(minCutEfficacy.isFinite() && minCutEfficacy >= 0.0) { "minCutEfficacy must be >= 0" }
        require(cutTailingOffRelative.isFinite() && cutTailingOffRelative >= 0.0) {
            "cutTailingOffRelative must be >= 0"
        }
        require(modelCutMinFractionalPart.isFinite() && modelCutMinFractionalPart > 0.0 &&
            modelCutMinFractionalPart < 0.5) {
            "modelCutMinFractionalPart must be in (0, 0.5)"
        }
        require(schedulingCompletionMinGap.isFinite() && schedulingCompletionMinGap >= 0.0) {
            "schedulingCompletionMinGap must be >= 0"
        }
    }

    companion object {
        val DEFAULT: CutTuning = CutTuning()
    }
}
