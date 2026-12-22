package com.eignex.klause.factor.global

import com.eignex.klause.factor.bool.internals.reifiedDegree
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.global.internals.countPresentOccurrences
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.arrays.binarySearchLong
import com.eignex.util.collections.MutableLongIntMap

internal class ReifiedNValueInvariant(
    private val auxBoolVar: Int,
    private val n: Int,
    private val xs: IntArray,
    private val mode: NValue.Mode,
    private val presents: IntArray,
    private val exceptSorted: LongArray,
    private val presentFn: (LocalSearchState, Int) -> Boolean,
) : Invariant {

    private fun isExcepted(value: Long): Boolean =
        exceptSorted.isNotEmpty() && exceptSorted.binarySearchLong(value) >= 0

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val counts = MutableLongIntMap()
        var distinct = 0
        for (i in xs.indices) {
            state.checkScoringWork()
            if (!presentFn(state, i)) continue
            val value = state.assignment.intValue(xs[i])
            val prev = counts.getOrDefault(value, 0)
            counts.put(value, prev + 1)
            if (prev == 0 && !isExcepted(value)) distinct++
        }
        state.refPayload[factorId] = NValueState(counts, distinct)
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val s = state.refPayload[factorId] as NValueState
        val holds = reifiedNValueDistance(mode, s.distinctCount.toLong(), state.assignment.intValue(n)) == 0L
        return state.assignment.boolValue(auxBoolVar) != holds
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val s = state.refPayload[factorId] as NValueState
        return degree(
            aux = state.assignment.boolValue(auxBoolVar),
            distinct = s.distinctCount,
            nVal = state.assignment.intValue(n),
            softCap = state.violationSoftCap,
        )
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val aux = state.assignment.boolValue(auxBoolVar)
        val before = degree(aux, s.distinctCount, state.assignment.intValue(n), state.violationSoftCap)
        val newDistinct = simulateDistinct(state, s, intVar, newValue)
        val newN = if (intVar == n) newValue else state.assignment.intValue(n)
        return degree(aux, newDistinct, newN, state.violationSoftCap) - before
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return 0
        val aux = state.assignment.boolValue(auxBoolVar)
        val nBefore = if (intVar == n) oldValue else state.assignment.intValue(n)
        val before = degree(aux, s.distinctCount, nBefore, state.violationSoftCap)
        val occurrences = countPresentOccurrences(xs, intVar, state) { st, i -> presentFn(st, i) }
        if (occurrences > 0) {
            val oldCount = s.counts.getOrDefault(oldValue, 0)
            val after = oldCount - occurrences
            if (after == 0) {
                s.counts.remove(oldValue)
                if (!isExcepted(oldValue)) s.distinctCount--
            } else {
                s.counts.put(oldValue, after)
            }
            val newCount = s.counts.getOrDefault(cur, 0)
            if (newCount == 0 && !isExcepted(cur)) s.distinctCount++
            s.counts.put(cur, newCount + occurrences)
        }
        return degree(aux, s.distinctCount, state.assignment.intValue(n), state.violationSoftCap) - before
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val oldAux = state.assignment.boolValue(auxBoolVar)
        val newAux = if (boolVar == auxBoolVar) !oldAux else oldAux
        val before = degree(oldAux, s.distinctCount, nVal, state.violationSoftCap)
        var distinct = s.distinctCount
        if (presents.isNotEmpty()) {
            val touched = MutableLongIntMap()
            for (i in presents.indices) {
                state.checkScoringWork()
                if (Lit.variable(presents[i]) != boolVar) continue
                val wasP = presentFn(state, i)
                val value = state.assignment.intValue(xs[i])
                touched.addTo(value, if (wasP) -1 else 1)
            }
            touched.forEach { value, delta ->
                val cntBefore = s.counts.getOrDefault(value, 0)
                val cntAfter = cntBefore + delta
                if (cntBefore == 0 && cntAfter > 0 && !isExcepted(value)) distinct++
                if (cntBefore > 0 && cntAfter == 0 && !isExcepted(value)) distinct--
            }
        }
        return degree(newAux, distinct, nVal, state.violationSoftCap) - before
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val nowAux = state.assignment.boolValue(auxBoolVar)
        val oldAux = if (boolVar == auxBoolVar) !nowAux else nowAux
        val before = degree(oldAux, s.distinctCount, nVal, state.violationSoftCap)
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val nowP = presentFn(state, i)
            val value = state.assignment.intValue(xs[i])
            if (nowP) {
                val prev = s.counts.getOrDefault(value, 0)
                if (prev == 0 && !isExcepted(value)) s.distinctCount++
                s.counts.put(value, prev + 1)
            } else {
                val after = s.counts.getOrDefault(value, 0) - 1
                if (after == 0) {
                    s.counts.remove(value)
                    if (!isExcepted(value)) s.distinctCount--
                } else {
                    s.counts.put(value, after)
                }
            }
        }
        return degree(nowAux, s.distinctCount, nVal, state.violationSoftCap) - before
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        sink.addBoolFlip(auxBoolVar)
        val s = state.refPayload[factorId] as NValueState
        val nDom = state.rootDomains[n]
        val dLong = s.distinctCount.toLong()
        if (state.assignment.boolValue(auxBoolVar) && dLong in nDom) {
            sink.addChannelingIntSet(state, n, dLong)
        } else {
            nDom.forEachCandidate(state.rng) { candidate ->
                if (candidate != state.assignment.intValue(n)) sink.addChannelingIntSet(state, n, candidate)
            }
        }
        for (i in xs.indices) {
            state.checkScoringWork()
            if (!presentFn(state, i)) continue
            val d = state.rootDomains[xs[i]]
            val cur = state.assignment.intValue(xs[i])
            var pick: Long? = null
            d.forEachCandidate(state.rng) { if (pick == null && it != cur) pick = it }
            pick?.let { sink.addChannelingIntSet(state, xs[i], it) }
        }
    }

    private fun degree(aux: Boolean, distinct: Int, nVal: Long, softCap: Int): Int {
        val raw = reifiedNValueDistance(mode, distinct.toLong(), nVal)
        return reifiedDegree(aux, raw == 0L) { compressViolation(raw, softCap) }
    }

    private fun simulateDistinct(state: LocalSearchState, s: NValueState, intVar: Int, newValue: Long): Int {
        var occurrences = 0
        for (i in xs.indices) {
            state.checkScoringWork()
            if (xs[i] == intVar && presentFn(state, i)) occurrences++
        }
        if (occurrences == 0) return s.distinctCount
        val old = state.assignment.intValue(intVar)
        if (old == newValue) return s.distinctCount
        var distinct = s.distinctCount
        val oldCount = s.counts.getOrDefault(old, 0)
        if (oldCount - occurrences == 0 && !isExcepted(old)) distinct--
        val newCount = s.counts.getOrDefault(newValue, 0)
        if (newCount == 0 && !isExcepted(newValue)) distinct++
        return distinct
    }
}
