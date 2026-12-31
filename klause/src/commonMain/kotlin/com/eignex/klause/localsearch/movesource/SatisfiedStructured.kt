package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink

/**
 * Feasibility-preserving structured moves drawn from currently-satisfied factors. Each satisfied
 * factor pushes moves it knows preserve its own satisfaction (e.g. a `Linear EQ` pair-shift that
 * keeps the sum, a `Cardinality.exactlyOne` swap that keeps the count) via
 * [com.eignex.klause.localsearch.Invariant.proposeStructuredMoves].
 *
 * Draws [sampleCount] random factors, the first from the elected implicit set when there is one, and keeps
 * those not in the maintained violated set. Structured moves only matter once the search is at `cost == 0`
 * looking for objective-improving steps, so the source belongs to [Phase.Feasible].
 */
class SatisfiedStructured internal constructor(
    /** Factors to sample per call. */
    private val sampleCount: Int,
) : MoveSource {
    init {
        require(sampleCount >= 0) { "sampleCount >= 0, got $sampleCount" }
    }

    override val id: MoveSourceId = ID
    override val phase: Phase = Phase.Feasible
    override val pool: Pool = Pool.NoiseEligible

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        val total = state.problem.numFactors
        if (total == 0) return
        if (total <= sampleCount) {
            for (fid in 0 until total) {
                if (!state.violated.contains(fid)) proposeAsOwner(state, fid, sink)
            }
            return
        }
        val elected = if (sampleCount > 0) state.seeding.electedImplicit else null
        repeat(sampleCount) { draw ->
            val fid = if (draw == 0 && elected != null && elected.isNotEmpty()) {
                elected[state.rng.nextInt(elected.size)]
            } else {
                state.rng.nextInt(total)
            }
            if (!state.violated.contains(fid)) proposeAsOwner(state, fid, sink)
        }
    }

    // Attributing the proposer keeps `fid`'s moves on variables it owns past the implicit-solving owner filter.
    private fun proposeAsOwner(state: LocalSearchState, fid: Int, sink: MoveSink) {
        sink.proposer = fid
        state.factors[fid].proposeStructuredMoves(state, fid, sink)
        sink.proposer = MoveSink.NO_PROPOSER
    }

    /** Catalog identity. */
    companion object {
        /** Catalog id for this source. */
        val ID: MoveSourceId = MoveSourceId("satisfied-structured")
    }
}
