package com.eignex.klause.lp.cut

import com.eignex.util.numbers.saturatedMul

// Every tuning constant of cut separation and the cut pool that is not a float margin, in one place so that each can
// be read against the others. The float margins are in `CutMargins.kt`.

// Work-flush batch of every separator that meters its work.
internal const val SEPARATOR_POLL_BATCH: Long = 256L

// Maximum ULP nudges applied to the 2-row aggregation multiplier `λ = |a₁/a₂|` so the directed lower enclosure
// `(a1Z + (λ * a2Z).nextDown()).nextDown()` on the cancelled continuous column lands >= 0. Computing `|a₁/a₂|`,
// multiplying, and applying two `.nextDown()` steps introduces at most 3 ULPs of deficit; 4 ULPs covers the
// worst case with 1 ULP headroom, and exceeding it leaves the column uncancelled without distorting `λ`.
internal const val MODEL_CUT_AGG_MULTIPLIER_MAX_ULP_NUDGES: Int = 4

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

    // Largest cover right-hand side (`|C| - 1`) the value-indexed lifting DP runs on; larger covers emit unlifted
    // minimal cover cuts. Indexing by value keeps lifting O(|lifted| * rhs) regardless of row capacity `b`.
    val maxCoverLiftCapacity: Long = 4096L,

    // Model cuts: separation and selection. Near-parallel cuts above derived `modelCutMaxCosine` (`1 -
    // cutPoolMinOrthogonality`) are skipped; rows wider than max row width are skipped; exceeding row, pair, divisor,
    // column-degree, candidate, cut, or derived work caps stops that loop for the current call and returns cuts found
    // so far.
    val modelCutMaxMirRows: Int = 512,
    val modelCutMaxRowWidth: Int = 128,
    val modelCutMaxPairRows: Int = 64,
    val modelCutMaxColPairDegree: Int = 16,
    val modelCutMaxDivisorsPerRow: Int = 4,
    // Fewer MIR divisor trials per aggregated pair than single-row separation because pair generation scales with
    // shared-column incidence; exceeding it moves to the next candidate pair.
    val modelCutMaxAggDivisors: Int = 2,
    val modelCutMaxCandidates: Int = 64,
    val modelCutMaxCuts: Int = 16,

    // Model cuts: rows or intermediates exceeding integer coefficient, RHS, or exact bit-width caps skip that cut
    // candidate while keeping the base relaxation sound.
    val modelCutMaxIntCoeff: Long = 1_000_000_000L,
    val modelCutMaxIntRhs: Long = 1_000_000_000_000L,
    val modelCutMaxExactBits: Int = 128,

    // Root cut rounds: shared by root cut harvesting and `separateRootCuts`. Per-round cut and derived work caps end
    // one round; total rounds, total cuts, and total work caps finish root cut harvesting and proceed to search.
    // `rootCutRoundWorkDivisor` caps the divisor when splitting `rootCutWorkLimit` per round (`minOf(maxRounds, 2)`
    // gives Round 1 up to half the total work budget instead of starving model-cut separation at `work / maxRounds`
    // while still reserving budget for at least one follow-up round).
    // `maxRootCutsRowMultiplier` and `rootCutRowFloor` bound cumulative permanent root cuts in finite B&B relative to
    // the base LP row count (`minOf(maxRootCuts, maxOf(rootCutRowFloor, baseRowCount * maxRootCutsRowMultiplier))`),
    // preventing dense root cuts from bloating compact relaxations across initial and in-root restart rounds while
    // leaving larger models at `maxRootCuts`. Exceeding any cap stops adding further root cuts and continues search.
    val defaultRootCutRounds: Int = 6,
    val maxRootCutsPerRound: Int = 24,
    val maxRootCuts: Int = 128,
    val rootCutWorkLimit: Long = 2_000_000L,
    val rootCutRoundWorkDivisor: Int = 2,
    val maxRootCutsRowMultiplier: Int = 2,
    val rootCutRowFloor: Int = 16,

    // Tree-node cut rounds: share of `modelCutWorkLimit` spent per node cut call (quarter of a root round keeps
    // per-node separation cheap) and active cut-row ceiling as a multiple of `maxRootCuts` (skipping tree-node
    // separation once the basis is already heavily augmented so simplex solve cost stays bounded).
    val nodeCutWorkDivisor: Long = 4L,
    val nodeCutActiveRowCeilingMultiplier: Int = 2,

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

    // Per-call work limit for a tree-node local cut round (`modelCutWorkLimit / nodeCutWorkDivisor`).
    val nodeCutWorkLimit: Long
        get() = if (modelCutWorkLimit > 0L) (modelCutWorkLimit / nodeCutWorkDivisor).coerceAtLeast(1L) else 0L

    // Active cut-row ceiling above base rows beyond which tree-node local cut separation is skipped.
    val nodeCutMaxActiveCuts: Int get() = maxRootCuts * nodeCutActiveRowCeilingMultiplier

    // Fallback per-call work limit for clique and scheduling-completion separators when no LP root/node work budget is
    // supplied (`1_000_000` at defaults).
    val separatorWorkLimit: Long
        get() = if (rootCutWorkLimit > 0L) (rootCutWorkLimit / 2L).coerceAtLeast(1L) else 0L

    // Cumulative permanent root-cut ceiling scaled to `baseRowCount` and clamped to `maxRootCuts`.
    fun effectiveRootCutCap(baseRowCount: Int): Int {
        if (maxRootCuts <= 0) return 0
        val rowBudget = if (baseRowCount <= 0) {
            rootCutRowFloor.toLong()
        } else {
            maxOf(rootCutRowFloor.toLong(), saturatedMul(baseRowCount.toLong(), maxRootCutsRowMultiplier.toLong()))
        }
        return minOf(maxRootCuts.toLong(), rowBudget).toInt()
    }

    // Per-round root-cut cap scaled alongside `effectiveRootCutCap` so compact models do not pack the entire
    // cumulative root budget into one round.
    fun effectiveRootCutsPerRound(baseRowCount: Int): Int {
        val total = effectiveRootCutCap(baseRowCount)
        if (total <= 0 || maxRootCutsPerRound <= 0) return 0
        val rowPerRound = maxOf((rootCutRowFloor + 1) / 2, baseRowCount.coerceAtLeast(0))
        return minOf(maxRootCutsPerRound, total, rowPerRound)
    }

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
        require(modelCutMaxColPairDegree >= 0) { "modelCutMaxColPairDegree must be >= 0" }
        require(modelCutMaxDivisorsPerRow >= 0) { "modelCutMaxDivisorsPerRow must be >= 0" }
        require(modelCutMaxAggDivisors >= 0) { "modelCutMaxAggDivisors must be >= 0" }
        require(modelCutMaxCandidates >= 0) { "modelCutMaxCandidates must be >= 0" }
        require(modelCutMaxCuts >= 0) { "modelCutMaxCuts must be >= 0" }
        require(modelCutMaxIntCoeff >= 1L) { "modelCutMaxIntCoeff must be >= 1" }
        require(modelCutMaxIntRhs >= 1L) { "modelCutMaxIntRhs must be >= 1" }
        require(modelCutMaxExactBits >= 1) { "modelCutMaxExactBits must be >= 1" }
        require(defaultRootCutRounds >= 0) { "defaultRootCutRounds must be >= 0" }
        require(maxRootCutsPerRound >= 0) { "maxRootCutsPerRound must be >= 0" }
        require(maxRootCuts >= 0) { "maxRootCuts must be >= 0" }
        require(rootCutWorkLimit >= 0L) { "rootCutWorkLimit must be >= 0" }
        require(rootCutRoundWorkDivisor >= 1) { "rootCutRoundWorkDivisor must be >= 1" }
        require(maxRootCutsRowMultiplier >= 1) { "maxRootCutsRowMultiplier must be >= 1" }
        require(rootCutRowFloor >= 0) { "rootCutRowFloor must be >= 0" }
        require(nodeCutWorkDivisor > 0L) { "nodeCutWorkDivisor must be > 0" }
        require(nodeCutActiveRowCeilingMultiplier >= 1) { "nodeCutActiveRowCeilingMultiplier must be >= 1" }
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
