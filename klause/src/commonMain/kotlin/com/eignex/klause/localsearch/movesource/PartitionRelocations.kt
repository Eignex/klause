package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.PartitionRelocation

internal object PartitionRelocations : MoveSource {
    override val id = MoveSourceId("partition-relocations")
    override val phase = Phase.Feasible
    override val pool = Pool.ScoreOnly

    override fun generate(state: LocalSearchState, sink: MoveSink) {
        val partitions = state.projection.partitions
        if (partitions.isEmpty() || state.cost != 0L) return
        val plan = if (partitions.size == 1) partitions[0] else partitions[state.rng.nextInt(partitions.size)]
        val relocation = PartitionRelocation(state, plan)
        if (relocation.numGroups == 0) return
        val limit = sink.size + PROPOSALS
        repeat(ATTEMPTS) {
            if (sink.size >= limit) return
            val component = state.rng.nextInt(plan.members.size)
            val target = state.rng.nextInt(relocation.numGroups + 1) + 1
            relocation.offer(component, target, sink)
        }
    }

    private const val PROPOSALS = 4
    private const val ATTEMPTS = 24
}
