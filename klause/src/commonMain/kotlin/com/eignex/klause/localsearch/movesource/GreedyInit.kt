package com.eignex.klause.localsearch.movesource

import com.eignex.klause.backtrack.PROPAGATION_WORK_PER_NODE
import com.eignex.klause.localsearch.DefinitionalSweep.SweepNode
import com.eignex.klause.localsearch.ElementResultDefinition
import com.eignex.klause.localsearch.INITIALIZATION_BATCH
import com.eignex.klause.localsearch.LiteralIntDefinition
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.probeDefinitions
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
        initial: Boolean,
    ) {
        private var next = 0

        // Trial rollbacks affect the order of the violated set. Preserve cheap starts and restarts.
        // Once the first pass has spent a work unit per candidate value, save redundant refreshes.
        private var remaining = PROPAGATION_WORK_PER_NODE * state.tuning.greedyInitMaxTries
        private val refreshWork = if (!initial || state.problem.numRealVars != 0) work else WorkMeter { units ->
            remaining = (remaining - units).coerceAtLeast(0L)
            work?.charge(units)
        }

        fun advance(stop: () -> Boolean): Boolean {
            if (next == order.size) return true
            state.repairInitialization(refreshWork) {
                while (next < order.size && !stop()) {
                    repairCoordinate(state, order[next++], eligibility, remaining == 0L)
                    work?.charge(1L)
                }
            }
            return next == order.size
        }
    }

    private fun repairCoordinate(state: LocalSearchState, v: Int, eligibility: MoveSink, incremental: Boolean) {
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
            repairInteger(state, intId, incremental)
        }
    }

    private fun repairInteger(state: LocalSearchState, intId: Int, incremental: Boolean) {
        val domain = state.rootDomains[intId]
        if (domain.isFixed) return
        val cur = state.assignment.intValue(intId)
        val maxTries = state.tuning.greedyInitMaxTries
        val few = domain.spanOrNull(maxTries.toLong())
        // Anchored draws read the original value. Other draws and enumeration are independent
        // of the previous trial, so advance straight to the next value and commit the winner once.
        val chain = incremental && (few != null || !state.model.anchoredSampling) &&
            canChainTrials(state, intId, cur)
        var bestCost = state.cost
        var bestVal = cur
        repeat(few?.size ?: maxTries) { idx ->
            val candidate = few?.valueAt(idx) ?: state.randomIntValue(intId)
            if (candidate == cur) return@repeat
            state.apply(Move.IntSet(intId, candidate))
            if (state.cost < bestCost) {
                bestCost = state.cost
                bestVal = candidate
            }
            if (!chain) state.apply(Move.IntSet(intId, cur))
        }
        if (bestVal != state.assignment.intValue(intId)) state.apply(Move.IntSet(intId, bestVal))
    }

    // A partial definition can leave an earlier trial's output in place. Only chain trials
    // when every reachable definition writes a value for every input in the search domains.
    private fun canChainTrials(state: LocalSearchState, intId: Int, current: Long): Boolean {
        val net = state.invariants ?: return true
        if (!net.readsInt(intId)) return true
        val affected = checkNotNull(state.probeDefinitions(Move.IntSet(intId, current)))
        for (i in 0 until affected.size) {
            state.inspectionWork?.charge(1L)
            val node = net.node(affected[i])
            if (!node.outIsBool && !totalIntegerOutput(state, node)) return false
        }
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
