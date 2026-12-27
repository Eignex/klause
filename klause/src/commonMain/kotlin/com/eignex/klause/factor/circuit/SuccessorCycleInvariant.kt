package com.eignex.klause.factor.circuit

import com.eignex.klause.ir.randomValue
import com.eignex.klause.ir.values
import com.eignex.klause.localsearch.CircuitScoring
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntIntMap

internal open class SuccessorCycleInvariant(
    protected val succ: IntArray,
    protected val n: Int,
    private val scoring: CircuitScoring,
) : Invariant {

    protected val positionOfVar: IntIntMap = IntIntMap.build(succ, IntArray(n) { it }, absent = -1)

    protected fun seedFullCycle(state: LocalSearchState): Boolean {
        if (n == 0) return true
        if (n == 1) {
            val v = succ[0]
            if (0L !in state.rootDomains[v]) return false
            if (state.assumptions.isFrozenInt(v)) return state.assignment.intValue(v) == 0L
            state.assignment.setInt(v, 0L)
            return true
        }
        if (seedGreedyCycle(state)) return true
        return seedCanonicalCycle(state)
    }

    private fun seedCanonicalCycle(state: LocalSearchState): Boolean {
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

    // Randomized greedy Warnsdorff tour construction so sparse routing graphs and restarts explore varied tours.
    private fun seedGreedyCycle(state: LocalSearchState): Boolean {
        val frozenNext = IntArray(n) { -1 }
        val hasFrozenIn = BooleanArray(n)
        for (i in 0 until n) {
            val v = succ[i]
            if (!state.assumptions.isFrozenInt(v)) continue
            val t = nodeOf(state.assignment.intValue(v))
            if (t < 0 || t == i || hasFrozenIn[t]) return false
            frozenNext[i] = t
            hasFrozenIn[t] = true
        }
        val order = IntArray(n)
        val visited = BooleanArray(n)
        val candidates = IntArray(n)
        repeat(CIRCUIT_SEED_ATTEMPTS) {
            visited.fill(false)
            val start = state.rng.nextInt(n)
            var cur = start
            visited[start] = true
            order[0] = start
            var ok = true
            for (step in 1 until n) {
                val forced = frozenNext[cur]
                val next = if (forced >= 0) {
                    if (visited[forced]) -1 else forced
                } else {
                    pickGreedyNext(state, cur, visited, hasFrozenIn, candidates)
                }
                if (next < 0) {
                    ok = false
                    break
                }
                visited[next] = true
                order[step] = next
                cur = next
            }
            if (!ok) return@repeat
            val last = order[n - 1]
            val closes = if (frozenNext[last] >= 0) {
                frozenNext[last] == start
            } else {
                start.toLong() in state.rootDomains[succ[last]]
            }
            if (!closes) return@repeat
            for (k in 0 until n) {
                val from = order[k]
                val to = order[(k + 1) % n]
                if (frozenNext[from] < 0) state.assignment.setInt(succ[from], to.toLong())
            }
            return true
        }
        return false
    }

    private fun pickGreedyNext(
        state: LocalSearchState,
        cur: Int,
        visited: BooleanArray,
        hasFrozenIn: BooleanArray,
        candidates: IntArray,
    ): Int {
        val dom = state.rootDomains[succ[cur]]
        var count = 0
        for (t in 0 until n) {
            if (t == cur || visited[t] || hasFrozenIn[t]) continue
            if (t.toLong() in dom) candidates[count++] = t
        }
        if (count == 0) return -1
        if (count == 1) return candidates[0]
        var best = candidates[0]
        var bestDeg = Int.MAX_VALUE
        var ties = 0
        for (ci in 0 until count) {
            val cand = candidates[ci]
            val cDom = state.rootDomains[succ[cand]]
            val deg = cDom.valueCount.coerceAtMost(n.toLong()).toInt()
            if (deg < bestDeg) {
                bestDeg = deg
                best = cand
                ties = 1
            } else if (deg == bestDeg) {
                ties++
                if (state.rng.nextInt(ties) == 0) best = cand
            }
        }
        return best
    }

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
        val relocation = SuccessorRelocation.inCycle(nextOf, v, p, a) ?: return false
        val parts = ArrayList<Move.IntSet>(3)
        relocation.forEachArc { node, successor ->
            val variable = succ[node]
            val value = successor.toLong()
            if (value in state.rootDomains[variable]) parts.add(Move.IntSet(variable, value))
        }
        if (parts.size != 3) return false
        sink.addCompound(parts)
        return true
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
        val vPred = succ[pred]
        val vIns = succ[insert]
        val vLast = succ[last]
        if (after.toLong() !in state.rootDomains[vPred]) return false
        if (first.toLong() !in state.rootDomains[vIns]) return false
        if (insertNext.toLong() !in state.rootDomains[vLast]) return false
        sink.addCompound(
            listOf(
                Move.IntSet(vPred, after.toLong()),
                Move.IntSet(vIns, first.toLong()),
                Move.IntSet(vLast, insertNext.toLong()),
            ),
        )
        return true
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
        if (v.toLong() !in state.rootDomains[succ[pu]]) return false
        if (su.toLong() !in state.rootDomains[succ[v]]) return false
        if (u.toLong() !in state.rootDomains[succ[pv]]) return false
        if (sv.toLong() !in state.rootDomains[succ[u]]) return false
        sink.addCompound(
            listOf(
                Move.IntSet(succ[pu], v.toLong()),
                Move.IntSet(succ[v], su.toLong()),
                Move.IntSet(succ[pv], u.toLong()),
                Move.IntSet(succ[u], sv.toLong()),
            ),
        )
        return true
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
        val parts = ArrayList<Move.IntSet>(len + 1)
        if (c.toLong() !in state.rootDomains[succ[a]]) return false
        parts.add(Move.IntSet(succ[a], c.toLong()))
        for (k in len - 1 downTo 1) {
            val from = segment[k]
            val to = segment[k - 1]
            if (to.toLong() !in state.rootDomains[succ[from]]) return false
            parts.add(Move.IntSet(succ[from], to.toLong()))
        }
        if (d.toLong() !in state.rootDomains[succ[b]]) return false
        parts.add(Move.IntSet(succ[b], d.toLong()))
        sink.addCompound(parts)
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

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val pos = positionOfVar[intVar]
        if (pos < 0) return 0
        return scoring.applyIntSet(state, factorId, pos)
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
