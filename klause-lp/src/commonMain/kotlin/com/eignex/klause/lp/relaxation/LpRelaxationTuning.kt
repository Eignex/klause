package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.scheduling.DEFAULT_MAKESPAN_LINK_ROUNDS
import com.eignex.klause.util.TuningBounds

// Every tuning constant of relaxation assembly, in one place so that each can be read against the others.

// Immutable heuristic tuning constants for relaxation assembly. Defaults match historical behavior.
@InternalKlauseApi
data class LpRelaxationTuning(
    // Per-hull auxiliary LP column budgets. LpAutoConfig's size guard shares them, so it estimates each enabled hull
    // against the same thresholds the builders skip at (leaving enforcement to CP). Compact single-layer hulls
    // (Table, NValue, GlobalCardinality, Element, Circuit) use hullCompactMaxColumns; layered and time-indexed hulls
    // (Mdd, time-indexed Cumulative) use hullExpandedMaxColumns.
    val hullCompactMaxColumns: Int = 1024,
    val hullExpandedMaxColumns: Int = 4096,

    // Widest knapsack row Boolean RLT multiplies out; each adds O(width) product columns. Wider rows and excess
    // product columns keep the base linear relaxation without RLT products.
    val maxRltRow: Int = 8,
    val maxRltColumns: Int = 256,

    // Latest deadline − earliest start; wider horizons skip time-indexed Cumulative for weaker energetic/CP bounds.
    val maxTiHorizon: Int = 512,

    // Cumulative and makespan rows: schedules with more tasks skip emitting the energetic makespan row.
    val maxCumulativeRowTasks: Int = 1024,

    // Tasks a makespan variable must dominate before its row is worth emitting.
    val minMakespanCover: Int = 2,

    // Rows per scheduling factor, keeping only the top makespan variables by coverage.
    val maxMakespanVars: Int = 4,

    // Follows [DEFAULT_MAKESPAN_LINK_ROUNDS]; configurable per LP tuning profile.
    val makespanLinkRounds: Long = DEFAULT_MAKESPAN_LINK_ROUNDS,
) {
    init {
        TuningBounds.nonNegative(hullCompactMaxColumns, "hullCompactMaxColumns")
        TuningBounds.nonNegative(hullExpandedMaxColumns, "hullExpandedMaxColumns")
        TuningBounds.nonNegative(maxRltRow, "maxRltRow")
        TuningBounds.nonNegative(maxRltColumns, "maxRltColumns")
        TuningBounds.nonNegative(maxTiHorizon, "maxTiHorizon")
        TuningBounds.nonNegative(maxCumulativeRowTasks, "maxCumulativeRowTasks")
        TuningBounds.positive(minMakespanCover, "minMakespanCover")
        TuningBounds.nonNegative(maxMakespanVars, "maxMakespanVars")
        TuningBounds.nonNegative(makespanLinkRounds, "makespanLinkRounds")
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT: LpRelaxationTuning = LpRelaxationTuning()
    }
}
