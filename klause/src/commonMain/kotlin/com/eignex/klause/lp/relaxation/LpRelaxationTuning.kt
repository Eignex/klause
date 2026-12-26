package com.eignex.klause.lp.relaxation

// Every tuning constant of relaxation assembly, in one place so that each can be read against the others.

// Immutable heuristic tuning constants for relaxation assembly. Defaults match historical behavior.
internal data class LpRelaxationTuning(
    // Per-hull auxiliary LP column budgets. LpAutoConfig's size guard shares them, so it estimates each enabled hull
    // against the same thresholds the builders skip at (leaving enforcement to CP). Compact single-layer hulls
    // (Table, NValue, GlobalCardinality, Element, Circuit) use hullCompactMaxColumns; layered and time-indexed hulls
    // (Regular, Mdd, time-indexed Cumulative) use hullExpandedMaxColumns.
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

    // Relaxations per harvested makespan link. A FIFO pass relaxes each link at most once per round and a chain
    // of k links settles within k rounds; stopping early leaves smaller but still valid makespan offsets.
    val makespanLinkRounds: Long = 64L,
) {
    init {
        require(hullCompactMaxColumns >= 0) { "hullCompactMaxColumns must be >= 0" }
        require(hullExpandedMaxColumns >= 0) { "hullExpandedMaxColumns must be >= 0" }
        require(maxRltRow >= 0) { "maxRltRow must be >= 0" }
        require(maxRltColumns >= 0) { "maxRltColumns must be >= 0" }
        require(maxTiHorizon >= 0) { "maxTiHorizon must be >= 0" }
        require(maxCumulativeRowTasks >= 0) { "maxCumulativeRowTasks must be >= 0" }
        require(minMakespanCover >= 1) { "minMakespanCover must be >= 1" }
        require(maxMakespanVars >= 0) { "maxMakespanVars must be >= 0" }
        require(makespanLinkRounds >= 0L) { "makespanLinkRounds must be >= 0" }
    }

    companion object {
        val DEFAULT: LpRelaxationTuning = LpRelaxationTuning()
    }
}
