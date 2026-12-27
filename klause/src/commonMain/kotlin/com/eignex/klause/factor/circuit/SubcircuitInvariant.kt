package com.eignex.klause.factor.circuit

import com.eignex.klause.localsearch.CircuitScoring
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.solution.Move

internal class SubcircuitInvariant(succ: IntArray, n: Int, scoring: CircuitScoring) :
    SuccessorCycleInvariant(succ, n, scoring) {

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.intPayload[factorId] == 0) return
        for (i in succ.indices) {
            val v = succ[i]
            val cur = state.assignment.intValue(v)
            if (i.toLong() != cur && i.toLong() in state.rootDomains[v]) sink.addChannelingIntSet(state, v, i.toLong())
            proposeSuccessorTargets(state, v, except = cur, sink)
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (n < 2) return
        val nextOf = IntArray(n) { nodeOf(state.assignment.intValue(succ[it])) }
        val active = BooleanArray(n)
        var activeCount = 0
        for (i in 0 until n) {
            val s = nextOf[i]
            if (s !in 0 until n) return
            if (s != i) {
                active[i] = true
                activeCount++
            }
        }
        val predOf = IntArray(n) { -1 }
        for (i in 0 until n) if (active[i]) predOf[nextOf[i]] = i
        val activeNodes = IntArray(activeCount)
        val excludedNodes = IntArray(n - activeCount)
        var ai = 0
        var ei = 0
        for (i in 0 until n) if (active[i]) activeNodes[ai++] = i else excludedNodes[ei++] = i
        var emitted = 0
        var attempts = 0
        while (emitted < SUBCIRCUIT_STRUCTURED_MOVE_CAP &&
            attempts < SUBCIRCUIT_STRUCTURED_MOVE_CAP * SUBCIRCUIT_MOVE_ATTEMPT_STRIDE
        ) {
            attempts++
            when (state.rng.nextInt(3)) {
                0 -> {
                    if (proposeCycleNeighborhoodMove(state, nextOf, predOf, activeNodes, activeCount, sink)) {
                        emitted++
                    }
                }

                1 -> {
                    if (activeCount < 2) continue
                    val v = activeNodes[state.rng.nextInt(activeCount)]
                    val p = predOf[v]
                    val nv = nextOf[v]
                    if (p < 0) continue
                    if (nv.toLong() !in state.rootDomains[succ[p]]) continue
                    if (v.toLong() !in state.rootDomains[succ[v]]) continue
                    sink.addCompound(listOf(Move.IntSet(succ[p], nv.toLong()), Move.IntSet(succ[v], v.toLong())))
                    emitted++
                }

                else -> {
                    if (activeCount == 0 && excludedNodes.size >= 2) {
                        val u = excludedNodes[state.rng.nextInt(excludedNodes.size)]
                        val v = excludedNodes[state.rng.nextInt(excludedNodes.size)]
                        if (u == v) continue
                        if (v.toLong() !in state.rootDomains[succ[u]] || u.toLong() !in state.rootDomains[succ[v]]) {
                            continue
                        }
                        sink.addCompound(listOf(Move.IntSet(succ[u], v.toLong()), Move.IntSet(succ[v], u.toLong())))
                        emitted++
                        continue
                    }
                    if (activeCount < 2 || excludedNodes.isEmpty()) continue
                    val u = excludedNodes[state.rng.nextInt(excludedNodes.size)]
                    val a = activeNodes[state.rng.nextInt(activeCount)]
                    val b = nextOf[a]
                    if (u.toLong() !in state.rootDomains[succ[a]]) continue
                    if (b.toLong() !in state.rootDomains[succ[u]]) continue
                    sink.addCompound(listOf(Move.IntSet(succ[a], u.toLong()), Move.IntSet(succ[u], b.toLong())))
                    emitted++
                }
            }
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        if (n < 2) return false
        if (seedFullCycle(state)) return true
        return seedTwoCycleWithExcluded(state)
    }

    private fun seedTwoCycleWithExcluded(state: LocalSearchState): Boolean {
        for (i in 0 until n) {
            if (state.assumptions.isFrozenInt(succ[i])) return false
        }
        for (u in 0 until n) {
            val du = state.rootDomains[succ[u]]
            for (v in u + 1 until n) {
                if (v.toLong() !in du || u.toLong() !in state.rootDomains[succ[v]]) continue
                var restSelfLoop = true
                for (w in 0 until n) {
                    if (w != u && w != v && w.toLong() !in state.rootDomains[succ[w]]) {
                        restSelfLoop = false
                        break
                    }
                }
                if (!restSelfLoop) continue
                for (w in 0 until n) {
                    val target = when (w) {
                        u -> v.toLong()
                        v -> u.toLong()
                        else -> w.toLong()
                    }
                    state.assignment.setInt(succ[w], target)
                }
                return true
            }
        }
        return false
    }
}
