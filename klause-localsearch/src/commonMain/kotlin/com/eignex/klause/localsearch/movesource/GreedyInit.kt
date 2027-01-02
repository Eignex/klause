package com.eignex.klause.localsearch.movesource

import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.localsearch.ElementResultDefinition
import com.eignex.klause.localsearch.INITIALIZATION_BATCH
import com.eignex.klause.localsearch.LiteralIntDefinition
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.feedsDefinitions
import com.eignex.klause.localsearch.probeDefinitions
import com.eignex.klause.solution.Move
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.work.complete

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

    internal fun pass(state: LocalSearchState): Pass = preparation(state).iterator().complete()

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
        for (i in order.indices) {
            order[i] = i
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
        yield(Pass(state, order, eligibility, work, initial))
    }

    internal inner class Pass(
        private val state: LocalSearchState,
        private val order: IntArray,
        private val eligibility: MoveSink,
        private val work: WorkMeter?,
        private val initial: Boolean,
    ) {
        private var next = 0

        fun advance(stop: () -> Boolean): Boolean {
            if (next == order.size) return true
            state.repairInitialization(work) {
                while (next < order.size && !stop()) {
                    repairCoordinate(state, order[next++], eligibility, initial)
                    work?.charge(1L)
                }
            }
            return next == order.size
        }
    }

    private fun repairCoordinate(state: LocalSearchState, v: Int, eligibility: MoveSink, initial: Boolean) {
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
            repairInteger(state, intId, initial)
        }
    }

    private fun repairInteger(state: LocalSearchState, intId: Int, initial: Boolean) {
        val domain = state.rootDomains[intId]
        if (domain.isFixed) return
        val cur = state.assignment.intValue(intId)
        val maxTries = state.tuning.greedyInitMaxTries
        val few = domain.spanOrNull(maxTries.toLong())
        val direct = initial && !state.feedsDefinitions(MoveSink.encodeIntSet(intId), null)
        // An integer tie keeps the current value. Skip trials that cannot lower any degree,
        // consuming the same random draws so later coordinates see the same candidates.
        if (initial && settled(state, intId, cur)) {
            if (few == null) repeat(maxTries) { state.randomIntValue(intId) }
            return
        }
        var bestCost = state.cost
        var bestVal = cur
        repeat(few?.size ?: maxTries) { idx ->
            val candidate = few?.valueAt(idx) ?: state.randomIntValue(intId)
            if (candidate == cur) return@repeat
            val cost = if (direct) directTrial(state, intId, candidate) else null
            val trial = cost ?: applyTrial(state, intId, candidate, cur)
            if (trial < bestCost) {
                bestCost = trial
                bestVal = candidate
            }
        }
        if (bestVal != cur) state.apply(Move.IntSet(intId, bestVal))
    }

    private fun applyTrial(state: LocalSearchState, intId: Int, candidate: Long, current: Long): Long {
        state.apply(Move.IntSet(intId, candidate))
        val cost = state.cost
        state.apply(Move.IntSet(intId, current))
        return cost
    }

    // Removing and reinserting a violation can change the order sampled by the walk.
    // Only additions remain at the tail and disappear without disturbing that order.
    private fun directTrial(state: LocalSearchState, intId: Int, candidate: Long): Long? {
        var cost = state.cost
        var visits = 0L
        state.forEachIntFactorDelta(intId, candidate) { id, delta ->
            visits++
            if (delta < 0 && state.factorDegree[id] == -delta) {
                state.inspectionWork?.charge(visits)
                return null
            }
            cost += delta
        }
        state.inspectionWork?.charge(visits)
        return cost
    }

    private fun settled(state: LocalSearchState, intId: Int, current: Long): Boolean {
        if (state.problem.numRealVars != 0 || !satisfied(state, state.projection.intOccurrences[intId])) return false
        val net = state.invariants ?: return true
        if (!net.readsInt(intId)) return true
        val affected = checkNotNull(state.probeDefinitions(Move.IntSet(intId, current)))
        for (i in 0 until affected.size) {
            state.inspectionWork?.charge(1L)
            val node = net.node(affected[i])
            // Partial definitions need a trial even on a tie: restoring the input may leave a trial output.
            if (!node.outIsBool && !totalIntegerOutput(state, node)) return false
            val rows = if (node.outIsBool) state.projection.boolOccurrences else state.projection.intOccurrences
            if (!satisfied(state, rows[node.out])) return false
        }
        return true
    }

    private fun satisfied(state: LocalSearchState, rows: IntArray): Boolean {
        for (i in rows.indices) {
            if (state.factorDegree[rows[i]] != 0) {
                state.inspectionWork?.charge(i + 1L)
                return false
            }
        }
        state.inspectionWork?.charge(rows.size.toLong())
        return true
    }

    private fun totalIntegerOutput(state: LocalSearchState, node: SweepNode): Boolean {
        if (state.rootDomains[node.out].min == Long.MIN_VALUE) return false
        return when (node) {
            is SweepNode.IntDef, is LiteralIntDefinition -> true
            is ElementResultDefinition -> {
                val index = state.rootDomains[node.factor.idx]
                node.factor.positionOrNone(index.min) >= 0 && node.factor.positionOrNone(index.max) >= 0
            }
            else -> false
        }
    }
}
