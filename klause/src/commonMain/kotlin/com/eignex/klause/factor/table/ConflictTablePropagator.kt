package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.overlapsRange
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork

internal class ConflictTablePropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val xs: IntArray,
    private val tuples: LongArray,
    private val arity: Int,
    private val numTuples: Int,
    private val hi: LongArray?,
) : InterruptiblePropagator {

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(xs)

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, xs)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        for (r in 0 until numTuples) {
            state.checkFiniteWork()
            val base = r * arity
            var matchesAll = true
            var escapingCol = -1
            var escapingCount = 0
            for (c in 0 until arity) {
                val lo = tuples[base + c]
                val hiC = hi?.get(base + c) ?: lo
                if (lo == Long.MIN_VALUE && hiC == Long.MAX_VALUE) continue
                val v = xs[c]
                val dom = state.intDomains[v]
                if (!dom.overlapsRange(lo, hiC)) {
                    matchesAll = false
                    break
                }
                if (dom.min < lo || dom.max > hiC) {
                    escapingCol = c
                    escapingCount++
                    if (escapingCount >= 2) break
                }
            }
            if (!matchesAll || escapingCount >= 2) continue
            if (escapingCount == 0) return false
            val lo = tuples[base + escapingCol]
            val hiC = hi?.get(base + escapingCol) ?: lo
            val v = xs[escapingCol]
            val ant = collectHoleAndBoundAntecedents(state, xs)
            if (!pruneInterval(state, v, lo, hiC, ant)) return false
        }
        return true
    }

    private fun pruneInterval(
        state: PropagationState,
        v: Int,
        lo: Long,
        hiC: Long,
        ant: IntArray?,
    ): Boolean {
        if (lo == hiC) return state.excludeIntValue(v, lo, ant)
        val dom = state.intDomains[v]
        val curMin = dom.min
        val curMax = dom.max
        if (lo <= curMin) {
            if (hiC == Long.MAX_VALUE) return false
            return state.tightenIntMin(v, hiC + 1L, ant)
        }
        if (hiC >= curMax) {
            if (lo == Long.MIN_VALUE) return false
            return state.tightenIntMax(v, lo - 1L, ant)
        }
        val span = (hiC - lo).toULong()
        if (span <= INTERIOR_PRUNE_CAP) {
            var value = lo
            while (true) {
                state.checkFiniteWork()
                if (value in dom && !state.excludeIntValue(v, value, ant)) return false
                if (value == hiC) break
                value++
            }
        }
        return true
    }

    private companion object {
        const val INTERIOR_PRUNE_CAP = 64UL
    }
}
