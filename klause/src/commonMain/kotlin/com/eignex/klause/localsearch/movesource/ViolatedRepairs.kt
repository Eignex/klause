package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.MoveSink

/**
 * Repair moves drawn from sampled violated factors. Draws `min(sampleCount, violated.size)`
 * uniformly-random violated factors and asks each for its repair-move suggestions via
 * [com.eignex.klause.localsearch.Invariant.proposeRepairMoves].
 */
class ViolatedRepairs(
    /** Number of violated factors to sample per [generate] (capped at the violated count). */
    private val sampleCount: Int,
) : MoveSource {
    private var useTuningDefault: Boolean = false

    init {
        require(sampleCount >= 1) { "sampleCount >= 1, got $sampleCount" }
    }

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Infeasible
    override val pool: Pool = Pool.NoiseEligible

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        if (state.violated.isEmpty()) return
        val count = if (useTuningDefault) state.tuning.defaultViolatedSample else sampleCount
        repeat(minOf(count, state.violated.size)) {
            val fid = state.violated.random(state.rng)
            val previous = sink.proposer
            sink.proposer = fid
            try {
                state.factors[fid].proposeRepairMoves(state, fid, sink)
            } finally {
                sink.proposer = previous
            }
        }
    }

    /** Catalog identity and the single-draw opener instance. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("violated-repairs")

        /** Single-factor draw, the focused WalkSAT/probSAT/SA opener. */
        val SINGLE: ViolatedRepairs = ViolatedRepairs(sampleCount = 1)

        internal fun tunedDefault(): ViolatedRepairs =
            ViolatedRepairs(LocalSearchTuning.DEFAULT.defaultViolatedSample).also { it.useTuningDefault = true }
    }
}
