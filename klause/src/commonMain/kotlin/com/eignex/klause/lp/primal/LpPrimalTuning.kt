package com.eignex.klause.lp.primal

// Heuristic tuning constants for shared LP primal heuristics (`lp.primal`).
// Float margins live in `LpPrimalMargins.kt`.
internal data class LpPrimalTuning(
    // LP-re-solved diving: divingMaxSteps scales with BnbConfig.plungeLimit (16, 1.5x to cover deeper fractional
    // dives without dominating node cost) and divingStepIterations is half BnbConfig.maxProbeIterationsPerSide
    // (100) so one dive step costs at most half a strong-branching probe side. Exceeding either finishes remaining
    // unfixed discrete variables greedily with CP-propagation rounding.
    val divingMaxSteps: Int = 24,
    val divingStepIterations: Int = 50,
    // Diving cadence: half of BnbTuning.roundingHeuristicCadence (8), so LP diving runs on every 4th fractional
    // heuristic attempt when fast directed rounding did not produce a feasible witness; skipped attempts proceed
    // directly to branching.
    val divingCadence: Long = 4L,
    // RINS: rinsCadence matches BnbTuning.roundingHeuristicCadence (8) and rinsMaxSubLpIterations matches
    // BnbConfig.maxProbeIterationsPerSide (100), bounding one restricted sub-LP solve to a single probe side;
    // rinsMinAgreeFraction (0.2) skips RINS when fewer than 20% of unfixed discrete columns agree with the
    // incumbent, where fixing leaves almost the full subproblem (Danna, Rothberg and Le Pape 2005). Exceeding
    // rinsMaxSubLpIterations or falling below rinsMinAgreeFraction aborts RINS for that node without affecting
    // tree search.
    val rinsCadence: Long = 8L,
    val rinsMaxSubLpIterations: Int = 100,
    val rinsMinAgreeFraction: Double = 0.2,
    // RENS (Relaxation Enforced Neighborhood Search, Berthold 2014): fixes unfixed discrete columns already integral
    // in the node LP relaxation when at least rensMinIntegralFraction qualify, solves the restricted sub-LP capped at
    // rensMaxSubLpIterations (matching rinsMaxSubLpIterations), and dives on the remaining fractional columns.
    // Skipped or failed attempts proceed directly to branching.
    val rensCadence: Long = 8L,
    val rensMaxSubLpIterations: Int = 100,
    val rensMinIntegralFraction: Double = 0.2,
    // Local Branching (Fischetti and Lodi 2003): searches a Hamming ball of radius localBranchingRadius around the
    // incumbent over unfixed binary columns when at least localBranchingMinBinaryCount binaries exist (otherwise the
    // ball covers nearly all assignments). Runs at half the RINS cadence because appending a scoped Hamming row
    // triggers a refactorization; exceeding sub-LP iterations or dive steps abandons the attempt without affecting
    // tree search.
    val localBranchingCadence: Long = 16L,
    val localBranchingRadius: Int = 10,
    val localBranchingMinBinaryCount: Int = 12,
    val localBranchingMaxSubLpIterations: Int = 100,
    val localBranchingMaxDiveSteps: Int = 16,
    // Root and periodic feasibility pump in B&B: pumpSliceFraction is half BnbTuning.rootCutSliceFraction (0.4),
    // leaving at least 40% of a root portfolio slice for branching after cuts and pump; pumpRounds and
    // pumpMaxRestarts are half BacktrackTuning.pumpRounds (20) and BacktrackTuning.pumpMaxRestarts (8) to fit
    // alongside root cuts inside a slice, while pumpMinFlip matches BacktrackTuning.pumpMinFlip (3). When no
    // incumbent has been found yet, pumpPeriodicCadence re-tries a bounded pump periodically at tree nodes to break
    // feasibility droughts; skipped once an incumbent exists. Exceeding any cap ends the pump and continues search.
    val pumpSliceFraction: Double = 0.2,
    val pumpRounds: Int = 10,
    val pumpMaxRestarts: Int = 4,
    val pumpMinFlip: Int = 3,
    val pumpPeriodicCadence: Long = 32L,
) {
    init {
        require(divingMaxSteps >= 0) { "divingMaxSteps must be >= 0" }
        require(divingStepIterations >= 1) { "divingStepIterations must be >= 1" }
        require(divingCadence >= 1L) { "divingCadence must be >= 1" }
        require(rinsCadence >= 1L) { "rinsCadence must be >= 1" }
        require(rinsMaxSubLpIterations >= 1) { "rinsMaxSubLpIterations must be >= 1" }
        require(rinsMinAgreeFraction.isFinite() && rinsMinAgreeFraction in 0.0..1.0) {
            "rinsMinAgreeFraction must be in [0, 1]"
        }
        require(rensCadence >= 1L) { "rensCadence must be >= 1" }
        require(rensMaxSubLpIterations >= 1) { "rensMaxSubLpIterations must be >= 1" }
        require(rensMinIntegralFraction.isFinite() && rensMinIntegralFraction in 0.0..1.0) {
            "rensMinIntegralFraction must be in [0, 1]"
        }
        require(localBranchingCadence >= 1L) { "localBranchingCadence must be >= 1" }
        require(localBranchingRadius >= 1) { "localBranchingRadius must be >= 1" }
        require(localBranchingMinBinaryCount >= 1) { "localBranchingMinBinaryCount must be >= 1" }
        require(localBranchingMaxSubLpIterations >= 1) { "localBranchingMaxSubLpIterations must be >= 1" }
        require(localBranchingMaxDiveSteps >= 0) { "localBranchingMaxDiveSteps must be >= 0" }
        require(pumpSliceFraction.isFinite() && pumpSliceFraction > 0.0 && pumpSliceFraction <= 1.0) {
            "pumpSliceFraction must be in (0, 1]"
        }
        require(pumpRounds >= 0) { "pumpRounds must be >= 0" }
        require(pumpMaxRestarts >= 0) { "pumpMaxRestarts must be >= 0" }
        require(pumpMinFlip >= 1) { "pumpMinFlip must be >= 1" }
        require(pumpPeriodicCadence >= 1L) { "pumpPeriodicCadence must be >= 1" }
    }

    companion object {
        val DEFAULT: LpPrimalTuning = LpPrimalTuning()
    }
}
