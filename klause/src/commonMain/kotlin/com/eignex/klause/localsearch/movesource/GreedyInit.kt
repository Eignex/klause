package com.eignex.klause.localsearch.movesource

import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.localsearch.INITIALIZATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move
import com.eignex.klause.util.WorkMeter

/**
 * Greedy-repair restart initializer. Walks variables in randomized order; for each, commits the
 * value that minimizes the current `state.cost`: a bool flip is kept unless it raises the cost; an int
 * var tries every value of a domain of at most 16 values, otherwise 16 sampled ones, and a tie keeps
 * the current value. A single forward pass with no fixed-point loop; it never raises the cost.
 *
 * Not a [MoveSource]: each commit changes the cost the next variable is evaluated against, so it mutates
 * the assignment in place instead of filling a sink. It aims at a low-violation start, not feasibility, so a
 * pass stopped early still leaves a valid start.
 */
class GreedyInit {
    /** Run one greedy-repair pass over [state], mutating its assignment in place, until [stop] says to end it. */
    fun run(state: LocalSearchState, stop: () -> Boolean = { false }) {
        pass(state).advance(stop)
    }

    internal fun pass(state: LocalSearchState): Pass = preparation(state).filterNotNull().first()

    internal fun preparation(
        state: LocalSearchState,
        work: WorkMeter? = null,
        initial: Boolean = false,
    ): Sequence<Pass?> = sequence {
        val problem = state.problem
        val varCount = problem.numBoolVars + problem.numIntVars
        val eligibility = MoveSink()
        eligibility.setRestrictions(state)
        val order = IntArray(varCount)
        yield(null)
        // Before the first move, fund one trial and rollback per incident factor. A coordinate
        // finishes atomically even if its alternatives or dependent definitions spend the remainder.
        var refreshes = if (initial) 0L else Long.MAX_VALUE
        for (i in order.indices) {
            order[i] = i
            if (initial) {
                val occurrences = if (i < problem.numBoolVars) {
                    state.projection.boolOccurrences[i]
                } else {
                    state.projection.intOccurrences[i - problem.numBoolVars]
                }
                refreshes += 2L * occurrences.size
            }
            work?.charge(1L)
            if ((i + 1) % INITIALIZATION_BATCH == 0) yield(null)
        }
        // Fisher-Yates shuffle on the state's RNG so the pass is deterministic for a given seed.
        for (i in order.size - 1 downTo 1) {
            val j = state.rng.nextInt(i + 1)
            val tmp = order[i]
            order[i] = order[j]
            order[j] = tmp
            work?.charge(1L)
            if (i % INITIALIZATION_BATCH == 0) yield(null)
        }
        // Keep cheap passes intact: truncating them changes the starting assignment for little
        // saved work. Allow at least one unit of charged search work per candidate value.
        val allowance = maxOf(refreshes, PROPAGATION_WORK_PER_NODE * state.tuning.greedyInitMaxTries)
        yield(Pass(state, order, eligibility, work, allowance))
    }

    internal inner class Pass(
        private val state: LocalSearchState,
        private val order: IntArray,
        private val eligibility: MoveSink,
        private val work: WorkMeter?,
        private var refreshes: Long,
    ) {
        private var next = 0
        private val refreshWork = if (refreshes == Long.MAX_VALUE) work else WorkMeter { units ->
            refreshes -= units
            work?.charge(units)
        }

        private val finished: Boolean get() = next == order.size || refreshes <= 0L

        fun advance(stop: () -> Boolean): Boolean {
            if (finished) return true
            state.repairInitialization(refreshWork) {
                while (!finished && !stop()) {
                    repairCoordinate(state, order[next++], eligibility)
                    work?.charge(1L)
                }
            }
            return finished
        }
    }

    private fun repairCoordinate(state: LocalSearchState, v: Int, eligibility: MoveSink) {
        val numBoolVars = state.problem.numBoolVars
        if (v < numBoolVars) {
            val boolId = v
            if (!eligibility.allowsBool(boolId)) return
            val baselineCost = state.cost
            state.apply(Move.BoolFlip(boolId))
            if (state.cost > baselineCost) state.apply(Move.BoolFlip(boolId))
        } else {
            val intId = v - numBoolVars
            if (!eligibility.allowsInt(intId)) return
            val d = state.rootDomains[intId]
            val cur = state.assignment.intValue(intId)
            if (d.isFixed) return
            val maxTries = state.tuning.greedyInitMaxTries
            var bestCost = state.cost
            var bestVal = cur
            val few = d.spanOrNull(maxTries.toLong())
            repeat(few?.size ?: maxTries) { idx ->
                val candidate = few?.valueAt(idx) ?: state.randomIntValue(intId)
                if (candidate == cur) return@repeat
                state.apply(Move.IntSet(intId, candidate))
                if (state.cost < bestCost) {
                    bestCost = state.cost
                    bestVal = candidate
                }
                state.apply(Move.IntSet(intId, cur))
            }
            if (bestVal != cur) state.apply(Move.IntSet(intId, bestVal))
        }
    }
}
