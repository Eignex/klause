package com.eignex.klause.factor.circuit

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntArrayList

internal class CircuitInvariant(succ: IntArray, n: Int, computeCost: (LocalSearchState, Int, Long) -> Int) :
    SuccessorCycleInvariant(succ, n, computeCost) {

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.intPayload[factorId] == 0) return
        for (i in succ.indices) proposeSuccessorTargets(state, succ[i], except = i.toLong(), sink)
        proposeMergeSwaps(state, sink)
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (n < 3) return
        val nextOf = IntArray(n) { nodeOf(state.assignment.intValue(succ[it])) }
        val predOf = IntArray(n) { -1 }
        for (i in 0 until n) {
            val s = nextOf[i]
            if (s in 0 until n) predOf[s] = i else return
        }
        var emitted = 0
        var attempts = 0
        while (emitted < CIRCUIT_MAX_SWAP_CANDIDATES &&
            attempts < CIRCUIT_MAX_SWAP_CANDIDATES * CIRCUIT_MOVE_ATTEMPT_STRIDE
        ) {
            attempts++
            val v = state.rng.nextInt(n)
            val p = predOf[v]
            if (p < 0) continue
            val a = state.rng.nextInt(n)
            val relocation = SuccessorRelocation.inCycle(nextOf, v, p, a) ?: continue
            val parts = ArrayList<Move.IntSet>(3)
            relocation.forEachArc { node, successor ->
                val variable = succ[node]
                val value = successor.toLong()
                if (value in state.rootDomains[variable]) parts.add(Move.IntSet(variable, value))
            }
            if (parts.size != 3) continue
            sink.addCompound(parts)
            emitted++
        }
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean = seedFullCycle(state)

    private fun proposeMergeSwaps(state: LocalSearchState, sink: MoveSink) {
        if (n < 3) return
        val cycleOf = IntArray(n) { -1 }
        var cycleId = 0
        val effective = IntArray(n) { i ->
            val s = state.assignment.intValue(succ[i])
            if (s < 0 || s >= n || s == i.toLong()) -1 else s.toInt()
        }
        val posOnPath = IntArray(n) { -1 }
        val pathBuf = IntArrayList()
        for (start in 0 until n) {
            if (cycleOf[start] != -1) continue
            pathBuf.clear()
            var cur = start
            while (cur >= 0 && cycleOf[cur] == -1 && posOnPath[cur] < 0) {
                posOnPath[cur] = pathBuf.size
                pathBuf.add(cur)
                cur = effective[cur]
            }
            if (cur >= 0 && posOnPath[cur] >= 0) {
                val cycleStartIdx = posOnPath[cur]
                for (idx in cycleStartIdx until pathBuf.size) cycleOf[pathBuf[idx]] = cycleId
                cycleId++
            }
            for (k in 0 until pathBuf.size) posOnPath[pathBuf[k]] = -1
        }
        if (cycleId < 2) return
        var swapsAdded = 0
        for (i in 0 until n) {
            if (swapsAdded >= CIRCUIT_MAX_SWAP_CANDIDATES) break
            if (cycleOf[i] < 0) continue
            for (j in i + 1 until n) {
                if (swapsAdded >= CIRCUIT_MAX_SWAP_CANDIDATES) break
                if (cycleOf[j] < 0 || cycleOf[j] == cycleOf[i]) continue
                val si = effective[i]
                val sj = effective[j]
                if (si < 0 || sj < 0) continue
                val di = state.rootDomains[succ[i]]
                val dj = state.rootDomains[succ[j]]
                if (sj.toLong() !in di || si.toLong() !in dj) continue
                sink.addCompound(listOf(Move.IntSet(succ[i], sj.toLong()), Move.IntSet(succ[j], si.toLong())))
                swapsAdded++
            }
        }
    }
}
