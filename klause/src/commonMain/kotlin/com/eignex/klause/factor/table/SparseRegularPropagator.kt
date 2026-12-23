package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.restrictIntToSurvivors
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongHashSet

internal class SparseRegularCsr(
    val numStates: Int,
    val outStart: IntArray,
    val outSym: LongArray,
    val outDst: IntArray,
    val isAccepting: BooleanArray,
) {
    fun transition(state: Int, symbol: Long): Int {
        var lo = outStart[state]
        var hi = outStart[state + 1] - 1
        while (lo <= hi) {
            val mid = (lo + hi) ushr 1
            val s = outSym[mid]
            when {
                s < symbol -> lo = mid + 1
                s > symbol -> hi = mid - 1
                else -> return outDst[mid]
            }
        }
        return 0
    }

    fun lowerBound(state: Int, symbol: Long): Int {
        var lo = outStart[state]
        var hi = outStart[state + 1]
        while (lo < hi) {
            val mid = (lo + hi) ushr 1
            if (outSym[mid] < symbol) lo = mid + 1 else hi = mid
        }
        return lo
    }

    companion object {
        fun build(
            numStates: Int,
            srcStates: IntArray,
            symbols: LongArray,
            dstStates: IntArray,
            accepting: IntArray,
        ): SparseRegularCsr {
            val order = argsortBy(srcStates.size) { a, b ->
                val cmpSrc = srcStates[a].compareTo(srcStates[b])
                if (cmpSrc != 0) cmpSrc else symbols[a].compareTo(symbols[b])
            }
            val outStart = IntArray(numStates + 2)
            val keptSym = LongArray(order.size)
            val keptDst = IntArray(order.size)
            val keptSrc = IntArray(order.size)
            var kept = 0
            for (i in order.indices) {
                val k = order[i]
                val s = srcStates[k]
                val sym = symbols[k]
                val d = dstStates[k]
                if (kept > 0 && keptSrc[kept - 1] == s && keptSym[kept - 1] == sym) {
                    require(keptDst[kept - 1] == d) {
                        "sparseRegular: nondeterministic transition ($s, $sym)"
                    }
                    continue
                }
                keptSrc[kept] = s
                keptSym[kept] = sym
                keptDst[kept] = d
                outStart[s + 1]++
                kept++
            }
            for (q in 1..numStates + 1) outStart[q] += outStart[q - 1]
            val isAccepting = BooleanArray(numStates + 1)
            for (q in accepting) isAccepting[q] = true
            return SparseRegularCsr(
                numStates = numStates,
                outStart = outStart,
                outSym = if (kept == keptSym.size) keptSym else keptSym.copyOf(kept),
                outDst = if (kept == keptDst.size) keptDst else keptDst.copyOf(kept),
                isAccepting = isAccepting,
            )
        }
    }
}

internal class SparseRegularPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val seq: IntArray,
    private val numStates: Int,
    srcStates: IntArray,
    symbols: LongArray,
    dstStates: IntArray,
    private val q0: Int,
    accepting: IntArray,
) : InterruptiblePropagator {

    private val csr = SparseRegularCsr.build(numStates, srcStates, symbols, dstStates, accepting)

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(seq)

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, seq)

    internal class Scratch(length: Int, states: Int) {
        val fwdStates = IntArrayList()
        val fwdOffsets = IntArray(length + 2)
        val seen = IntArray(states + 1)
        val first = IntArray(states + 1)
        val second = IntArray(states + 1)
        val supported = LongHashSet()

        fun clear() {
            fwdStates.clear()
            seen.fill(0)
            first.fill(0)
            second.fill(0)
        }
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val scratch = state.sparseRegularScratch?.takeIf {
            it.fwdOffsets.size >= seq.size + 2 && it.seen.size > numStates
        }?.also {
            state.sparseRegularScratch = null
            it.clear()
        } ?: Scratch(seq.size, numStates)
        val result = filter(state, scratch)
        if (scratch.fwdOffsets.size <= SPARSE_REGULAR_MAX_RETAINED &&
            scratch.seen.size <= SPARSE_REGULAR_MAX_RETAINED &&
            scratch.fwdStates.size <= SPARSE_REGULAR_MAX_RETAINED &&
            csr.outSym.size <= SPARSE_REGULAR_MAX_RETAINED
        ) state.sparseRegularScratch = scratch
        return result
    }

    private fun filter(state: PropagationState, scratch: Scratch): Boolean {
        val n = seq.size
        val fwdStates = scratch.fwdStates
        val fwdOffsets = scratch.fwdOffsets
        val seen = scratch.seen
        var stamp = 1

        fwdStates.add(q0)
        fwdOffsets[1] = 1
        for (i in 0 until n) {
            val v = seq[i]
            val dom = state.intDomains[v]
            val lo = dom.min
            val hi = dom.max
            stamp++
            val start = fwdOffsets[i]
            val end = fwdOffsets[i + 1]
            for (idx in start until end) {
                state.checkFiniteWork()
                val q = fwdStates[idx]
                val edgeEnd = csr.outStart[q + 1]
                var e = csr.lowerBound(q, lo)
                while (e < edgeEnd) {
                    state.checkFiniteWork()
                    val sym = csr.outSym[e]
                    if (sym > hi) break
                    if (sym in dom) {
                        val dst = csr.outDst[e]
                        if (seen[dst] != stamp) {
                            seen[dst] = stamp
                            fwdStates.add(dst)
                        }
                    }
                    e++
                }
            }
            fwdOffsets[i + 2] = fwdStates.size
            if (fwdOffsets[i + 2] == end) return false
        }

        var curBwd = scratch.first
        var nextBwd = scratch.second
        var curBwdMark = 1
        var acceptingReachable = 0
        for (idx in fwdOffsets[n] until fwdOffsets[n + 1]) {
            val q = fwdStates[idx]
            if (csr.isAccepting[q]) {
                curBwd[q] = curBwdMark
                acceptingReachable++
            }
        }
        if (acceptingReachable == 0) return false

        var ant: IntArray? = null
        var prepared = false
        val supported = scratch.supported
        for (i in n - 1 downTo 0) {
            val v = seq[i]
            val dom = state.intDomains[v]
            val lo = dom.min
            val hi = dom.max
            val prevMark = curBwdMark
            val nextMark = ++curBwdMark
            supported.clear()
            var nextAlive = 0
            for (idx in fwdOffsets[i] until fwdOffsets[i + 1]) {
                state.checkFiniteWork()
                val q = fwdStates[idx]
                val edgeEnd = csr.outStart[q + 1]
                var e = csr.lowerBound(q, lo)
                while (e < edgeEnd) {
                    state.checkFiniteWork()
                    val sym = csr.outSym[e]
                    if (sym > hi) break
                    if (curBwd[csr.outDst[e]] == prevMark && sym in dom) {
                        if (nextBwd[q] != nextMark) {
                            nextBwd[q] = nextMark
                            nextAlive++
                        }
                        supported.add(sym)
                    }
                    e++
                }
            }
            if (nextAlive == 0 || supported.isEmpty()) return false
            // Every support was checked against this live domain. Full coverage needs neither
            // a survivor snapshot nor a reason. Capture premises before the first actual edit.
            if (supported.size != dom.spanOrNull()?.size) {
                if (!prepared) {
                    ant = collectHoleAndBoundAntecedents(state, seq)
                    prepared = true
                }
                val survivors = supported.toLongArray()
                survivors.sort()
                if (!state.restrictIntToSurvivors(v, survivors, ant)) return false
            }
            val tmp = curBwd
            curBwd = nextBwd
            nextBwd = tmp
        }
        return true
    }
}
