package com.eignex.klause.factor.table

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap

internal class ConflictTableInvariant(
    private val xs: IntArray,
    private val tuples: LongArray,
    private val arity: Int,
    private val numTuples: Int,
    private val hi: LongArray?,
) : Invariant {

    private val rowsByVar: MutableIntObjectMap<IntArray> = run {
        val lists = MutableIntObjectMap<IntArrayList>()
        val lastRow = MutableIntObjectMap<Int>()
        for (r in 0 until numTuples) {
            val base = r * arity
            for (c in 0 until arity) {
                val lo = tuples[base + c]
                val hiC = hi?.get(base + c) ?: lo
                if (lo == Long.MIN_VALUE && hiC == Long.MAX_VALUE) continue
                val v = xs[c]
                if (lastRow[v] == r) continue
                lastRow.put(v, r)
                lists.getOrPut(v) { IntArrayList() }.add(r)
            }
        }
        val out = MutableIntObjectMap<IntArray>()
        lists.forEach { v, rows -> out.put(v, rows.toIntArray()) }
        out
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        var matches = 0
        for (r in 0 until numTuples) {
            if (rowMatches(state, r)) matches++
        }
        state.intPayload[factorId] = matches
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        state.intPayload[factorId] > 0

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(state.intPayload[factorId].toLong(), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val oldValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val rows = rowsByVar[intVar] ?: return 0
        var delta = 0
        for (r in rows) {
            state.checkScoringWork()
            val before = rowMatches(state, r)
            val after = rowMatches(state, r, overrideVar = intVar, overrideValue = newValue)
            if (before != after) delta += if (after) 1 else -1
        }
        val prev = state.intPayload[factorId]
        return compressViolation((prev + delta).toLong(), state.violationSoftCap) -
            compressViolation(prev.toLong(), state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        val rows = rowsByVar[intVar] ?: return 0
        var delta = 0
        for (r in rows) {
            val before = rowMatches(state, r, overrideVar = intVar, overrideValue = oldValue)
            val after = rowMatches(state, r)
            if (before != after) delta += if (after) 1 else -1
        }
        val prev = state.intPayload[factorId]
        val next = prev + delta
        state.intPayload[factorId] = next
        return compressViolation(next.toLong(), state.violationSoftCap) -
            compressViolation(prev.toLong(), state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (state.intPayload[factorId] <= 0) return
        for (r in 0 until numTuples) {
            state.checkScoringWork()
            if (!rowMatches(state, r)) continue
            val base = r * arity
            for (c in 0 until arity) {
                val lo = tuples[base + c]
                val hiC = hi?.get(base + c) ?: lo
                if (lo == Long.MIN_VALUE && hiC == Long.MAX_VALUE) continue
                val v = xs[c]
                var pick: Long? = null
                state.rootDomains[v].forEachCandidate(state.rng) { candidate ->
                    if (pick == null && (candidate < lo || candidate > hiC)) pick = candidate
                }
                pick?.let { sink.addChannelingIntSet(state, v, it) }
            }
            return
        }
    }

    private fun rowMatches(
        state: LocalSearchState,
        row: Int,
        overrideVar: Int = -1,
        overrideValue: Long = 0L,
    ): Boolean {
        val base = row * arity
        for (c in 0 until arity) {
            val lo = tuples[base + c]
            val hiC = hi?.get(base + c) ?: lo
            if (lo == Long.MIN_VALUE && hiC == Long.MAX_VALUE) continue
            val v = xs[c]
            val value = if (v == overrideVar) overrideValue else state.assignment.intValue(v)
            if (value < lo || value > hiC) return false
        }
        return true
    }
}
