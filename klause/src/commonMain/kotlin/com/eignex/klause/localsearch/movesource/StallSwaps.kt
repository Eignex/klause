package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.MoveSink

/**
 * Stall-gated int-pair swap proposals. Randomized rejection sampling: pick a violated factor, take
 * one of its int vars u, and pair it with either another var of the same factor or a var of a
 * frontier (variable-sharing) factor. A legal swap needs differing values and same-shaped domains —
 * swaps target permutation/assignment structure (course→period style vars over one value range)
 * where a single int-set breaks an equal-coefficient sum but a value exchange preserves it.
 *
 * [Pool.ScoreOnly]: a coordinated 2-variable move taken by the noise draw is a destructive
 * perturbation; score-picked it is the escape the single-set repair pool can't produce.
 * [Phase.Infeasible]: it is the feasibility-fight plateau buster.
 */
class StallSwaps(
    /** Cap on swap candidates produced per call. */
    private val cap: Int,
) : MoveSource {
    private var useTuningDefault: Boolean = false

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Infeasible
    override val pool: Pool = Pool.ScoreOnly

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        val effectiveCap = if (useTuningDefault) state.tuning.defaultStallSwapCap else cap
        if (effectiveCap <= 0 || state.violated.isEmpty()) return
        val rng = state.rng
        var budget = effectiveCap
        // Randomized rejection sampling; most draws on bool-only or single-var factors miss,
        // so allow a few attempts per requested swap before giving up.
        var attempts = effectiveCap * state.tuning.stallSwapAttemptsPerSwap
        while (budget > 0 && attempts-- > 0) {
            val fid = state.violated.random(rng)
            val vars = state.problem.factors[fid].intVars
            if (vars.isEmpty()) continue
            val u = vars[rng.nextInt(vars.size)]
            val w = if (vars.size >= 2 && rng.nextBoolean()) {
                vars[rng.nextInt(vars.size)]
            } else {
                val occ = state.projection.intOccurrences[u]
                if (occ.isEmpty()) continue
                val nvars = state.problem.factors[occ[rng.nextInt(occ.size)]].intVars
                if (nvars.isEmpty()) continue
                nvars[rng.nextInt(nvars.size)]
            }
            // Same-shaped domains only; ownership is left to the sink's owner filter.
            val swap = PairSwap.intSwapMove(state, u, w, sameShape = true, checkOwner = false) ?: continue
            sink.addCompound(swap.parts)
            budget--
        }
    }

    /** Catalog identity. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("stall-swaps")

        internal fun tunedDefault(): StallSwaps =
            StallSwaps(LocalSearchTuning.DEFAULT.defaultStallSwapCap).also { it.useTuningDefault = true }
    }
}
