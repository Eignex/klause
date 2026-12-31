package com.eignex.klause.localsearch.factor.circuit

import com.eignex.klause.factor.circuit.CIRCUIT_REPAIR_TARGETS
import com.eignex.klause.factor.circuit.CIRCUIT_TWO_OPT_MAX_SEGMENT
import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.CircuitScoring
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap

internal open class SuccessorCycleInvariant(
    protected val succ: IntArray,
    protected val n: Int,
    private val scoring: CircuitScoring,
) : Invariant {

    protected val positionOfVar: IntIntMap = IntIntMap.build(succ, IntArray(n) { it }, absent = -1)

    // Proposes Or-opt block relocations (len 2..3), 2-node swaps, and 2-opt segment reversals on a valid cycle.
    protected fun proposeCycleNeighborhoodMove(
        state: LocalSearchState,
        nextOf: IntArray,
        predOf: IntArray,
        nodes: IntArray,
        activeCount: Int,
        sink: MoveSink,
    ): Boolean {
        if (activeCount < 3) return false
        return when (if (activeCount < 4) 0 else state.rng.nextInt(4)) {
            0 -> proposeSingleRelocation(state, nextOf, predOf, nodes, activeCount, sink)
            1 -> proposeOrOptBlock(state, nextOf, predOf, nodes, activeCount, sink)
            2 -> proposeTwoNodeSwap(state, nextOf, predOf, nodes, activeCount, sink)
            else -> proposeTwoOpt(state, nextOf, nodes, activeCount, sink)
        }
    }

    protected fun proposeSingleRelocation(
        state: LocalSearchState,
        nextOf: IntArray,
        predOf: IntArray,
        nodes: IntArray,
        activeCount: Int,
        sink: MoveSink,
    ): Boolean {
        val v = nodes[state.rng.nextInt(activeCount)]
        val p = predOf[v]
        if (p < 0) return false
        val a = nodes[state.rng.nextInt(activeCount)]
        if (p == v || a == v || a == p || nextOf[p] != v || nextOf[a] == v) return false
        return proposeArcs(state, sink, intArrayOf(p, nextOf[v], a, v, v, nextOf[a]))
    }

    private fun proposeOrOptBlock(
        state: LocalSearchState,
        nextOf: IntArray,
        predOf: IntArray,
        nodes: IntArray,
        activeCount: Int,
        sink: MoveSink,
    ): Boolean {
        val len = if (activeCount >= 5 && state.rng.nextBoolean()) 3 else 2
        val first = nodes[state.rng.nextInt(activeCount)]
        val pred = predOf[first]
        if (pred < 0) return false
        var last = first
        val second = nextOf[first]
        if (len == 2) {
            last = second
        } else {
            last = nextOf[second]
        }
        val after = nextOf[last]
        val insert = nodes[state.rng.nextInt(activeCount)]
        if (insert == pred || insert == first || insert == second || insert == last) return false
        val insertNext = nextOf[insert]
        if (insertNext == first) return false
        return proposeArcs(state, sink, intArrayOf(pred, after, insert, first, last, insertNext))
    }

    private fun proposeTwoNodeSwap(
        state: LocalSearchState,
        nextOf: IntArray,
        predOf: IntArray,
        nodes: IntArray,
        activeCount: Int,
        sink: MoveSink,
    ): Boolean {
        val u = nodes[state.rng.nextInt(activeCount)]
        val v = nodes[state.rng.nextInt(activeCount)]
        if (u == v) return false
        val pu = predOf[u]
        val su = nextOf[u]
        val pv = predOf[v]
        val sv = nextOf[v]
        if (pu < 0 || pv < 0 || su == v || sv == u) return false
        return proposeArcs(state, sink, intArrayOf(pu, v, v, su, pv, u, u, sv))
    }

    private fun proposeTwoOpt(
        state: LocalSearchState,
        nextOf: IntArray,
        nodes: IntArray,
        activeCount: Int,
        sink: MoveSink,
    ): Boolean {
        val maxLen = minOf(activeCount - 2, CIRCUIT_TWO_OPT_MAX_SEGMENT)
        if (maxLen < 2) return false
        val len = 2 + state.rng.nextInt(maxLen - 1)
        val a = nodes[state.rng.nextInt(activeCount)]
        val b = nextOf[a]
        val segment = IntArray(len)
        var cur = b
        for (k in 0 until len) {
            segment[k] = cur
            cur = nextOf[cur]
        }
        val c = segment[len - 1]
        val d = cur
        if (c == a || d == b) return false
        val arcs = IntArrayList(2 * (len + 1))
        arcs.add(a)
        for (k in len - 1 downTo 0) {
            arcs.add(segment[k])
            arcs.add(segment[k])
        }
        arcs.add(d)
        return proposeArcs(state, sink, arcs.toIntArray())
    }

    // Proposes the (node, successor) pairs of `arcs` as one move, unless an arc leaves its root domain.
    protected fun proposeArcs(state: LocalSearchState, sink: MoveSink, arcs: IntArray): Boolean {
        for (k in arcs.indices step 2) if (arcs[k + 1].toLong() !in state.rootDomains[succ[arcs[k]]]) return false
        sink.addCompound(List(arcs.size / 2) { Move.IntSet(succ[arcs[2 * it]], arcs[2 * it + 1].toLong()) })
        return true
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun initialize(state: LocalSearchState, factorId: Int) {
        scoring.initialize(state, factorId)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean = state.intPayload[factorId] > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int = state.intPayload[factorId]

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val pos = positionOfVar[intVar]
        if (pos < 0) return 0
        return scoring.deltaIfIntSet(state, factorId, intVar, pos, newValue)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val pos = positionOfVar[intVar]
        if (pos >= 0) scoring.applyIntSet(state, factorId, pos)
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
            sink.addNeighbourSteps(state, v)
            repeat(CIRCUIT_REPAIR_TARGETS) { propose(d.randomValue(state.rng)) }
        }
    }
}
