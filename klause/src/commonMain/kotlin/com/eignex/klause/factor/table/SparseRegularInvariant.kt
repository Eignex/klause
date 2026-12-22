package com.eignex.klause.factor.table

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.IntArrayList

internal class SparseRegularInvariant(
    private val seq: IntArray,
    private val numStates: Int,
    srcStates: IntArray,
    symbols: LongArray,
    dstStates: IntArray,
    private val q0: Int,
    accepting: IntArray,
) : Invariant {

    private val csr = SparseRegularCsr.build(numStates, srcStates, symbols, dstStates, accepting)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        state.intPayload[factorId] = computeDistance(state)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        state.intPayload[factorId] > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(state.intPayload[factorId].toLong(), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val oldValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val before = state.intPayload[factorId]
        val after = computeDistance(state, overrideVar = intVar, overrideValue = newValue, interruptible = true)
        return compressViolation(after.toLong(), state.violationSoftCap) -
            compressViolation(before.toLong(), state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val before = state.intPayload[factorId]
        val after = computeDistance(state)
        state.intPayload[factorId] = after
        return compressViolation(after.toLong(), state.violationSoftCap) -
            compressViolation(before.toLong(), state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.intPayload[factorId] <= 0) return
        var cur = q0
        for (i in seq.indices) {
            state.checkScoringWork()
            val v = seq[i]
            val value = state.assignment.intValue(v)
            val next = csr.transition(cur, value)
            if (next == 0) {
                val dom = state.rootDomains[v]
                var emitted = 0
                for (e in csr.outStart[cur] until csr.outStart[cur + 1]) {
                    state.checkScoringWork()
                    val sym = csr.outSym[e]
                    if (sym != value && sym in dom) {
                        sink.addChannelingIntSet(state, v, sym)
                        if (++emitted >= MAX_REPAIR_MOVES) break
                    }
                }
                return
            }
            cur = next
        }
        val lastIdx = seq.lastIndex
        val v = seq[lastIdx]
        val value = state.assignment.intValue(v)
        val dom = state.rootDomains[v]
        var prev = q0
        for (i in 0 until lastIdx) {
            prev = csr.transition(prev, state.assignment.intValue(seq[i]))
            if (prev == 0) return
        }
        var emitted = 0
        for (e in csr.outStart[prev] until csr.outStart[prev + 1]) {
            state.checkScoringWork()
            val sym = csr.outSym[e]
            if (csr.isAccepting[csr.outDst[e]] && sym != value && sym in dom) {
                sink.addChannelingIntSet(state, v, sym)
                if (++emitted >= MAX_REPAIR_MOVES) break
            }
        }
    }

    internal class Scratch(states: Int) {
        val first = IntArray(states + 1)
        val second = IntArray(states + 1)
        val active = IntArrayList()
        val next = IntArrayList()
    }

    private fun computeDistance(
        state: LocalSearchState,
        overrideVar: Int = -1,
        overrideValue: Long = 0L,
        interruptible: Boolean = false,
    ): Int {
        val scratch = state.sparseRegularScratch?.takeIf { it.first.size > numStates }
            ?.also { state.sparseRegularScratch = null } ?: Scratch(numStates)
        val result = distance(state, overrideVar, overrideValue, interruptible, scratch)
        if (scratch.first.size <= MAX_RETAINED) state.sparseRegularScratch = scratch
        return result
    }

    private fun distance(
        state: LocalSearchState,
        overrideVar: Int,
        overrideValue: Long,
        interruptible: Boolean,
        scratch: Scratch,
    ): Int {
        val n = seq.size
        val inf = n + 1
        var curCost = scratch.first
        var nextCost = scratch.second
        var active = scratch.active
        var nextActive = scratch.next
        curCost.fill(inf, 0, numStates + 1)
        nextCost.fill(inf, 0, numStates + 1)
        active.clear()
        curCost[q0] = 0
        active.add(q0)
        for (i in 0 until n) {
            val v = seq[i]
            val value = if (v == overrideVar) overrideValue else state.assignment.intValue(v)
            nextActive.clear()
            for (idx in 0 until active.size) {
                if (interruptible) state.checkScoringWork()
                val q = active[idx]
                val base = curCost[q]
                val end = csr.outStart[q + 1]
                for (e in csr.outStart[q] until end) {
                    if (interruptible) state.checkScoringWork()
                    val dst = csr.outDst[e]
                    val cand = base + (if (csr.outSym[e] == value) 0 else 1)
                    if (cand < nextCost[dst]) {
                        if (nextCost[dst] == inf) nextActive.add(dst)
                        nextCost[dst] = cand
                    }
                }
                curCost[q] = inf
            }
            if (nextActive.isEmpty()) return inf
            val tmpCost = curCost
            curCost = nextCost
            nextCost = tmpCost
            val tmpActive = active
            active = nextActive
            nextActive = tmpActive
        }
        var best = inf
        for (idx in 0 until active.size) {
            val q = active[idx]
            if (csr.isAccepting[q] && curCost[q] < best) best = curCost[q]
        }
        return best
    }

    private companion object {
        const val MAX_RETAINED = 1 shl 16
        const val MAX_REPAIR_MOVES = 4
    }
}
