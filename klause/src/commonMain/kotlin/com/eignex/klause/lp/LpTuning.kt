package com.eignex.klause.lp

import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.relaxation.LpRelaxationTuning

// Every tuning constant of the model-facing LP layer that is not a float margin, in one place so that each can be
// read against the others. The float margins are in `LpMargins.kt`.

// Bounds the overrun on a wide model without the poll showing up next to the row work.
internal const val FBBT_CANCEL_POLL: Int = 64

// Work units relative to one simplex op: per term propagated by the interval prefilter, per entry of an exactly
// certified probe, and per big-integer term touched by the exact bound refutation.
internal const val FBBT_WORK_WEIGHT: Long = 10L
internal const val LP_CERTIFY_WORK_WEIGHT: Long = 183L
internal const val EXACT_REFUTATION_WORK_WEIGHT: Long = 161L

// Work charged for every source LP admission attempt, even when it declines or resumes a retained query.
internal const val SOURCE_LP_ADMISSION_WORK: Long = 1024L

// Immutable heuristic tuning constants for the LP layer (model-facing LP plus its subpackages and engine).
// Defaults match historical behavior.
internal data class LpTuning(
    // Hull encodings. Larger ones are skipped (leaving enforcement to CP): their selector and arc columns would
    // dominate the LP.
    val maxTableTuples: Int = 1024,
    val maxNValueCells: Int = 1024,
    val maxGccCells: Int = 1024,
    val maxRegularArcs: Int = 4096,
    val maxMddArcs: Int = 4096,
    val maxElementChoices: Int = 1024,

    // Presolve-time OBBT may run with no deadline, and each re-solve refactorizes on a large model; remaining open
    // sides stay unclosed for structural bounds or the open solver.
    val obbtMaxSideSolves: Int = 128,

    // Above this the initial factorization alone is an uninterruptible multi-minute call; switches from full-model
    // OBBT to weaker per-variable neighborhood OBBT.
    val obbtMaxLpRows: Int = 5_000,

    // Small enough for an instant factorization, large enough to span a variable's local bounding structure; farther
    // rows are omitted from the neighborhood relaxation.
    val obbtNeighborhoodRows: Int = 512,

    // A long dependency chain could take many interval-propagation passes; the residual is left to the LP pass.
    val fbbtMaxPasses: Int = 16,

    // Exact bound refutation. Enough sweeps for a long implication chain, few enough that a slowly-converging system
    // still stops; exceeding exits with no conclusion and falls through to the LP or open solver.
    val maxRefutationRounds: Int = 64,

    // A runaway backstop: at most one definition per variable can be eliminated; exceeding proceeds to divisibility
    // and interval propagation on partially reduced rows.
    val maxRefutationEliminations: Int = 4096,

    // Substitution densifies rows; past this width elimination stops early, keeping rows rewritten so far.
    val maxRefutationRowTerms: Int = 512,

    // Source LP funding. Exceeding sourceLpDefaultMaxOperations declines subsequent non-resumed admissions; exceeding
    // a quantum pauses the slice and resumes on the next quantum.
    val sourceLpDefaultMaxOperations: Int = 256,
    val sourceLpWorkQuantum: Long = 20_000_000L,

    val engine: LpEngineTuning = LpEngineTuning.DEFAULT,
    val bounding: LpBoundingTuning = LpBoundingTuning.DEFAULT,
    val cut: CutTuning = CutTuning.DEFAULT,
    val relaxation: LpRelaxationTuning = LpRelaxationTuning.DEFAULT,
) {
    init {
        require(maxTableTuples >= 0) { "maxTableTuples must be >= 0" }
        require(maxNValueCells >= 0) { "maxNValueCells must be >= 0" }
        require(maxGccCells >= 0) { "maxGccCells must be >= 0" }
        require(maxRegularArcs >= 0) { "maxRegularArcs must be >= 0" }
        require(maxMddArcs >= 0) { "maxMddArcs must be >= 0" }
        require(maxElementChoices >= 0) { "maxElementChoices must be >= 0" }
        require(obbtMaxSideSolves >= 0) { "obbtMaxSideSolves must be >= 0" }
        require(obbtMaxLpRows >= 0) { "obbtMaxLpRows must be >= 0" }
        require(obbtNeighborhoodRows >= 1) { "obbtNeighborhoodRows must be >= 1" }
        require(fbbtMaxPasses >= 0) { "fbbtMaxPasses must be >= 0" }
        require(maxRefutationRounds >= 0) { "maxRefutationRounds must be >= 0" }
        require(maxRefutationEliminations >= 0) { "maxRefutationEliminations must be >= 0" }
        require(maxRefutationRowTerms >= 1) { "maxRefutationRowTerms must be >= 1" }
        require(sourceLpDefaultMaxOperations >= 0) { "sourceLpDefaultMaxOperations must be >= 0" }
        require(sourceLpWorkQuantum >= 1L) { "sourceLpWorkQuantum must be >= 1" }
    }

    companion object {
        val DEFAULT: LpTuning = LpTuning()
    }
}
