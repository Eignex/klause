package com.eignex.klause.lp.primal

// Heuristic tuning constants for shared LP primal heuristics (`lp.primal`).
// Float margins live in `LpPrimalMargins.kt`.
internal data class LpPrimalTuning(
    // LP-re-solved diving: cap on fix-and-re-solve steps per dive and dual simplex pivots per step;
    // exceeding either finishes the remaining unfixed variables greedily with CP-propagation rounding.
    val divingMaxSteps: Int = 24,
    val divingStepIterations: Int = 50,
    // Run LP diving on every divingCadence-th fractional heuristic attempt below full rounding depth when
    // fast rounding did not produce a feasible witness; skipped attempts proceed directly to branching.
    val divingCadence: Long = 4L,
    // RINS: run every rinsCadence-th fractional heuristic attempt when a standing incumbent exists;
    // skip when fewer than rinsMinAgreeFraction of unfixed discrete columns agree with the incumbent;
    // exceeding rinsMaxSubLpIterations aborts RINS for that node without affecting tree search.
    val rinsCadence: Long = 8L,
    val rinsMaxSubLpIterations: Int = 100,
    val rinsMinAgreeFraction: Double = 0.2,
    // Root feasibility pump in B&B: cap slice time share to pumpSliceFraction so branching keeps budget;
    // exceeding pumpRounds or pumpMaxRestarts ends the pump and continues search.
    val pumpSliceFraction: Double = 0.2,
    val pumpRounds: Int = 10,
    val pumpMaxRestarts: Int = 4,
    val pumpMinFlip: Int = 3,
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
        require(pumpSliceFraction.isFinite() && pumpSliceFraction > 0.0 && pumpSliceFraction <= 1.0) {
            "pumpSliceFraction must be in (0, 1]"
        }
        require(pumpRounds >= 0) { "pumpRounds must be >= 0" }
        require(pumpMaxRestarts >= 0) { "pumpMaxRestarts must be >= 0" }
        require(pumpMinFlip >= 1) { "pumpMinFlip must be >= 1" }
    }

    companion object {
        val DEFAULT: LpPrimalTuning = LpPrimalTuning()
    }
}
