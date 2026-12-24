package com.eignex.klause.factor.circuit

import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntIntMap

internal open class SuccessorCycleInvariant(
    protected val succ: IntArray,
    protected val n: Int,
    protected val computeCost: (LocalSearchState, Int, Long) -> Int,
) : Invariant {

    protected val positionOfVar: IntIntMap = IntIntMap.build(succ, IntArray(n) { it }, absent = -1)

    protected fun seedFullCycle(state: LocalSearchState): Boolean {
        for (i in 0 until n) {
            val target = (i + 1) % n
            if (target.toLong() !in state.rootDomains[succ[i]]) return false
            if (state.assumptions.isFrozenInt(succ[i]) && state.assignment.intValue(succ[i]) != target.toLong()) {
                return false
            }
        }
        for (i in 0 until n) {
            if (!state.assumptions.isFrozenInt(succ[i])) state.assignment.setInt(succ[i], ((i + 1) % n).toLong())
        }
        return true
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.intPayload[factorId] = computeCost(state, -1, 0L)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = state.intPayload[factorId]

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val pos = positionOfVar[intVar]
        if (pos < 0) return 0
        val oldCost = state.intPayload[factorId]
        val newCost = computeCost(state, pos, newValue)
        return newCost - oldCost
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        if (positionOfVar[intVar] < 0) return 0
        val oldCost = state.intPayload[factorId]
        val newCost = computeCost(state, -1, 0L)
        state.intPayload[factorId] = newCost
        return newCost - oldCost
    }

    // A successor value as a node index, or -1 when it names no node; a wide value must not truncate into one.
    protected fun nodeOf(value: Long): Int = if (value in 0L until n.toLong()) value.toInt() else -1

    // Moves of one successor to its other values, sampled when there are many. The whole-domain and random
    // targets also leave out `except`.
    protected fun proposeSuccessorTargets(state: LocalSearchState, v: Int, except: Long, sink: MoveSink) {
        val cur = state.assignment.intValue(v)
        val d = state.rootDomains[v]
        fun propose(target: Long) {
            if (target != cur && target != except) sink.addChannelingIntSet(state, v, target)
        }
        if (d.valueCount <= CIRCUIT_REPAIR_TARGETS) {
            d.values.forEach { propose(it) }
        } else {
            if (cur < d.max) sink.addChannelingIntSet(state, v, d.higher(cur))
            if (cur > d.min) sink.addChannelingIntSet(state, v, d.lower(cur))
            repeat(CIRCUIT_REPAIR_TARGETS) { propose(d.randomValue(state.rng)) }
        }
    }
}
