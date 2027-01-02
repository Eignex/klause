package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.bounding.LpBoundingTuning
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.relaxation.LpRelaxationTuning
import com.eignex.klause.util.TuningBounds

// Every tuning constant of the model-facing LP layer that is not a float margin, in one place so that each can be
// read against the others. The float margins are in `LpMargins.kt`.

// Bounds the overrun on a wide model without the poll showing up next to the row work.
@InternalKlauseApi
const val FBBT_CANCEL_POLL: Int = 64

// Work units relative to one simplex op: per term propagated by the interval prefilter, per entry of an exactly
// certified probe, and per big-integer term touched by the exact bound refutation.
@InternalKlauseApi
const val FBBT_WORK_WEIGHT: Long = 10L

@InternalKlauseApi
const val LP_CERTIFY_WORK_WEIGHT: Long = 183L

@InternalKlauseApi
const val EXACT_REFUTATION_WORK_WEIGHT: Long = 161L

// Work charged for every source LP admission attempt, even when it declines or resumes a retained query.
@InternalKlauseApi
const val SOURCE_LP_ADMISSION_WORK: Long = 1024L

// Immutable heuristic tuning constants for the LP layer (model-facing LP plus its subpackages and engine).
// Defaults match historical behavior.
@InternalKlauseApi
data class LpTuning(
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

    // Source LP funding. Exceeding a quantum pauses the slice and resumes on the next quantum.
    val sourceLpWorkQuantum: Long = 20_000_000L,

    // Controlled-comparison cap on source LP operations per solve; Int.MAX_VALUE leaves operations unlimited.
    val sourceLpMaxOperations: Int = Int.MAX_VALUE,

    val engine: LpEngineTuning = LpEngineTuning.DEFAULT,
    val bounding: LpBoundingTuning = LpBoundingTuning.DEFAULT,
    val cut: CutTuning = CutTuning.DEFAULT,
    val relaxation: LpRelaxationTuning = LpRelaxationTuning.DEFAULT,
) {
    // Presolve-time OBBT side-solve cap: two sides per bounded variable (`2 * bounding.obbtMaxVars`, 128 at defaults);
    // remaining open sides stay unclosed for structural bounds or the open solver.
    val obbtMaxSideSolves: Int
        get() = minOf(bounding.obbtMaxVars.toLong() * 2L, Int.MAX_VALUE.toLong()).toInt()

    init {
        TuningBounds.nonNegative(obbtMaxLpRows, "obbtMaxLpRows")
        TuningBounds.positive(obbtNeighborhoodRows, "obbtNeighborhoodRows")
        TuningBounds.nonNegative(fbbtMaxPasses, "fbbtMaxPasses")
        TuningBounds.nonNegative(maxRefutationRounds, "maxRefutationRounds")
        TuningBounds.nonNegative(maxRefutationEliminations, "maxRefutationEliminations")
        TuningBounds.positive(maxRefutationRowTerms, "maxRefutationRowTerms")
        TuningBounds.positive(sourceLpWorkQuantum, "sourceLpWorkQuantum")
        TuningBounds.nonNegative(sourceLpMaxOperations, "sourceLpMaxOperations")
    }

    @InternalKlauseApi
    companion object {
        val DEFAULT: LpTuning = LpTuning()
    }
}
