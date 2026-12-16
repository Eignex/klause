package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.INITIALIZATION_BATCH
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink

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

    internal fun preparation(state: LocalSearchState): Sequence<Pass?> = sequence {
        val problem = state.problem
        val varCount = problem.numBoolVars + problem.numIntVars
        val eligibility = MoveSink()
        eligibility.setAssumptions(state.assumptions)
        eligibility.setInvariants(state.invariants)
        eligibility.setOwners(state.seeding.ownerInt)
        if (state.projection.clauseScoring != null) {
            yield(null)
            yield(Pass(state, null, eligibility))
            return@sequence
        }
        val order = IntArray(varCount)
        yield(null)
        for (i in order.indices) {
            order[i] = i
            if ((i + 1) % INITIALIZATION_BATCH == 0) yield(null)
        }
        // Fisher-Yates shuffle on the state's RNG so the pass is deterministic for a given seed.
        for (i in order.size - 1 downTo 1) {
            val j = state.rng.nextInt(i + 1)
            val tmp = order[i]
            order[i] = order[j]
            order[j] = tmp
            if (i % INITIALIZATION_BATCH == 0) yield(null)
        }
        yield(Pass(state, order, eligibility))
    }

    internal inner class Pass(
        private val state: LocalSearchState,
        private val order: IntArray?,
        private val eligibility: MoveSink,
    ) {
        private val size = order?.size ?: state.problem.numBoolVars
        private val booleanOrder = if (order == null) GreedyBooleanOrder(size) else null
        private var next = 0

        fun advance(stop: () -> Boolean): Boolean {
            if (next == size) return true
            state.repairInitialization {
                while (next < size && !stop()) {
                    val variable = order?.get(next) ?: drawBoolean()
                    next++
                    repairCoordinate(state, variable, eligibility)
                }
            }
            return next == size
        }

        private fun drawBoolean(): Int {
            val pending = checkNotNull(booleanOrder)
            val rank = if (pending.remaining == 1) 0 else state.rng.nextInt(pending.remaining)
            return pending.take(rank)
        }
    }

    private fun repairCoordinate(state: LocalSearchState, v: Int, eligibility: MoveSink) {
        val numBoolVars = state.problem.numBoolVars
        if (v < numBoolVars) {
            if (!eligibility.allowsBool(v)) return
            state.greedyBoolFlip(v)
        } else {
            val intId = v - numBoolVars
            if (!eligibility.allowsInt(intId)) return
            val d = state.rootDomains[intId]
            val cur = state.assignment.intValue(intId)
            if (d.isFixed) return
            val maxTries = 16
            var bestCost = state.cost
            var bestVal = cur
            val few = d.spanOrNull(maxTries.toLong())
            if (few != null) {
                for (idx in 0 until few.size) {
                    val candidate = few.valueAt(idx)
                    if (candidate == cur) continue
                    state.apply(Move.IntSet(intId, candidate))
                    if (state.cost < bestCost) {
                        bestCost = state.cost
                        bestVal = candidate
                    }
                    state.apply(Move.IntSet(intId, cur))
                }
            } else {
                repeat(maxTries) {
                    val candidate = state.randomIntValue(intId)
                    if (candidate == cur) return@repeat
                    state.apply(Move.IntSet(intId, candidate))
                    if (state.cost < bestCost) {
                        bestCost = state.cost
                        bestVal = candidate
                    }
                    state.apply(Move.IntSet(intId, cur))
                }
            }
            if (bestVal != cur) state.apply(Move.IntSet(intId, bestVal))
        }
    }
}
