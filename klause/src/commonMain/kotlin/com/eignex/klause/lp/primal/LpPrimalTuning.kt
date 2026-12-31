package com.eignex.klause.lp.primal

import com.eignex.klause.util.TuningBounds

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
    // Root and periodic feasibility pump in B&B: pumpRounds and pumpMaxRestarts are half
    // BacktrackTuning.pumpRounds (20) and BacktrackTuning.pumpMaxRestarts (8), while pumpMinFlip matches
    // BacktrackTuning.pumpMinFlip (3). When no incumbent has been found yet, pumpPeriodicCadence re-tries a bounded
    // pump periodically at tree nodes to break feasibility droughts; skipped once an incumbent exists. Exceeding any
    // cap ends the pump and continues search.
    val pumpRounds: Int = 10,
    val pumpMaxRestarts: Int = 4,
    val pumpMinFlip: Int = 3,
    val pumpPeriodicCadence: Long = 32L,
    // Slices a root dive may end in before it is given up. An interrupted dive restarts from the root optimum, so one
    // longer than every slice would otherwise hold the search at its root. Exceeding it loses a candidate point only.
    val rootDiveMaxInterruptions: Int = 3,
) {
    init {
        TuningBounds.nonNegative(divingMaxSteps, "divingMaxSteps")
        TuningBounds.positive(divingStepIterations, "divingStepIterations")
        TuningBounds.positive(divingCadence, "divingCadence")
        TuningBounds.positive(rinsCadence, "rinsCadence")
        TuningBounds.positive(rinsMaxSubLpIterations, "rinsMaxSubLpIterations")
        TuningBounds.fraction(rinsMinAgreeFraction, "rinsMinAgreeFraction")
        TuningBounds.positive(rensCadence, "rensCadence")
        TuningBounds.positive(rensMaxSubLpIterations, "rensMaxSubLpIterations")
        TuningBounds.fraction(rensMinIntegralFraction, "rensMinIntegralFraction")
        TuningBounds.positive(localBranchingCadence, "localBranchingCadence")
        TuningBounds.positive(localBranchingRadius, "localBranchingRadius")
        TuningBounds.positive(localBranchingMinBinaryCount, "localBranchingMinBinaryCount")
        TuningBounds.positive(localBranchingMaxSubLpIterations, "localBranchingMaxSubLpIterations")
        TuningBounds.nonNegative(localBranchingMaxDiveSteps, "localBranchingMaxDiveSteps")
        TuningBounds.nonNegative(pumpRounds, "pumpRounds")
        TuningBounds.nonNegative(pumpMaxRestarts, "pumpMaxRestarts")
        TuningBounds.positive(pumpMinFlip, "pumpMinFlip")
        TuningBounds.positive(pumpPeriodicCadence, "pumpPeriodicCadence")
        TuningBounds.positive(rootDiveMaxInterruptions, "rootDiveMaxInterruptions")
    }

    companion object {
        val DEFAULT: LpPrimalTuning = LpPrimalTuning()
    }
}
