package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.GLOBAL_MOVE_ATTEMPT_STRIDE
import com.eignex.klause.factor.global.GLOBAL_STRUCTURED_MOVE_CAP
import com.eignex.klause.factor.global.NValue
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OptionalPresence.isPresentInAssignment
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.localsearch.factor.global.internals.countPresentOccurrences
import com.eignex.klause.localsearch.factor.global.internals.forEachPresenceChange
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.klause.localsearch.firstCandidate
import com.eignex.klause.localsearch.randomCandidate
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.saturatedDistance

internal class NValueInvariant(private val factor: NValue) : Invariant {
    private val n = factor.n
    private val xs = factor.xs
    private val presents = factor.presents
    private val exceptValues = factor.exceptSet.toSet()
    private val eliminationMoves = NValueEliminationMoves(factor, exceptValues)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val s = NValueState(MutableLongIntMap(), 0)
        for (i in xs.indices) {
            if (isPresentInAssignment(presents, i, state)) count(s, state.assignment.intValue(xs[i]), 1)
        }
        state.refPayload[factorId] = s
    }

    private fun count(s: NValueState, value: Long, delta: Int) {
        val before = s.counts.getOrDefault(value, 0)
        val after = before + delta
        check(after >= 0) { "nvalue: absent occurrence without prior count" }
        if (after == 0) s.counts.remove(value) else s.counts.put(value, after)
        s.distinctCount += distinctChange(value, before, after)
    }

    private fun distinctChange(value: Long, before: Int, after: Int): Int = when {
        (before > 0) == (after > 0) || value in exceptValues -> 0
        after > 0 -> 1
        else -> -1
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val s = state.refPayload[factorId] as NValueState
        return factor.distance(s.distinctCount, state.assignment.intValue(n)) > 0L
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val s = state.refPayload[factorId] as NValueState
        val raw = factor.distance(s.distinctCount, state.assignment.intValue(n))
        return compressViolation(raw, state.violationSoftCap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val before = factor.distance(s.distinctCount, state.assignment.intValue(n))
        val newDistinct = simulateDistinct(state, s, intVar, newValue)
        val newN = if (intVar == n) newValue else state.assignment.intValue(n)
        return state.violationChange(before = before, after = factor.distance(newDistinct, newN))
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        val s = state.refPayload[factorId] as NValueState
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return
        val occurrences = state.countPresentOccurrences(xs, presents, intVar)
        if (occurrences > 0) {
            count(s, oldValue, -occurrences)
            count(s, cur, occurrences)
        }
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val before = factor.distance(s.distinctCount, nVal)
        var distinct = s.distinctCount
        val touched = MutableLongIntMap()
        state.forEachPresenceChange(
            xs, presents, boolVar, applying = false, visit = { state.checkScoringWork() },
        ) { value, delta -> touched.addTo(value, delta) }
        touched.forEach { value, delta ->
            val present = s.counts.getOrDefault(value, 0)
            distinct += distinctChange(value, present, present + delta)
        }
        return state.violationChange(before = before, after = factor.distance(distinct, nVal))
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        if (presents.isEmpty()) return
        val s = state.refPayload[factorId] as NValueState
        state.forEachPresenceChange(xs, presents, boolVar, applying = true) { value, delta -> count(s, value, delta) }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val s = state.refPayload[factorId] as NValueState
        val nv = state.assignment.intValue(n)
        val nDom = state.rootDomains[n]
        if (s.distinctCount.toLong() in nDom) sink.addChannelingIntSet(state, n, s.distinctCount.toLong())
        val increase = nv > s.distinctCount
        for (i in xs.indices) {
            state.checkScoringWork()
            if (!isPresentInAssignment(presents, i, state)) continue
            val variable = xs[i]
            val cur = state.assignment.intValue(variable)
            val canLeave = cur in exceptValues || s.counts.getOrDefault(cur, 0) > 1
            if (canLeave != increase) continue
            val domain = state.rootDomains[variable]
            val pick = if (increase) {
                domain.firstCandidate(state) { it != cur && it !in exceptValues && s.counts.getOrDefault(it, 0) == 0 }
            } else {
                firstOccupiedOrExcept(state, s, domain, cur)
            }
            if (pick != null) sink.addChannelingIntSet(state, variable, pick)
        }
        if (!increase && state.violated.size == 1) {
            eliminationMoves.propose(state, factorId, s.distinctCount, sink, allowRepairChain = false)
        }
    }

    // Searching the occupied and excepted values avoids scanning a wide integer domain.
    private fun firstOccupiedOrExcept(state: LocalSearchState, s: NValueState, dom: IntDomain, cur: Long): Long? {
        for (v in exceptValues) {
            state.checkScoringWork()
            if (v != cur && v in dom) return v
        }
        s.counts.forEach { v, _ ->
            state.checkScoringWork()
            if (v != cur && v in dom) return v
        }
        return null
    }

    private fun randomOccupiedOrExcept(
        state: LocalSearchState,
        s: NValueState,
        dom: IntDomain,
        variable: Int,
        cur: Long,
    ): Long? {
        var pick: Long? = null
        var seen = 0
        fun consider(w: Long) {
            state.checkScoringWork()
            if (w == cur || w !in dom) return
            if (variable == n && factor.distance(s.distinctCount, w) != 0L) return
            seen++
            if (state.rng.nextInt(seen) == 0) pick = w
        }
        for (w in exceptValues) consider(w)
        s.counts.forEach { w, _ -> if (w !in exceptValues) consider(w) }
        return pick
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val s = state.refPayload[factorId] as NValueState
        attemptMoves(GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) {
            state.checkScoringWork()
            val i = state.rng.nextInt(xs.size)
            if (!isPresentInAssignment(presents, i, state)) return@attemptMoves false
            val v = state.assignment.intValue(xs[i])
            val occ = state.countPresentOccurrences(xs, presents, xs[i])
            val cv = s.counts.getOrDefault(v, 0)
            val vDies = v !in exceptValues && cv - occ == 0
            val dom = state.rootDomains[xs[i]]
            val pick = if (vDies) {
                dom.randomCandidate(state) { w ->
                    w != v && w !in exceptValues && s.counts.getOrDefault(w, 0) == 0 &&
                        (xs[i] != n || factor.distance(s.distinctCount, w) == 0L)
                }
            } else {
                randomOccupiedOrExcept(state, s, dom, xs[i], v)
            }
            sink.addChannelingIntSet(state, xs[i], pick ?: return@attemptMoves false)
            true
        }
        eliminationMoves.propose(state, factorId, s.distinctCount, sink)
    }

    private fun simulateDistinct(state: LocalSearchState, s: NValueState, intVar: Int, newValue: Long): Int {
        val occurrences = state.countPresentOccurrences(xs, presents, intVar) { state.checkScoringWork() }
        if (occurrences == 0) return s.distinctCount
        val old = state.assignment.intValue(intVar)
        if (old == newValue) return s.distinctCount
        val oldCount = s.counts.getOrDefault(old, 0)
        val newCount = s.counts.getOrDefault(newValue, 0)
        return s.distinctCount + distinctChange(old, oldCount, oldCount - occurrences) +
            distinctChange(newValue, newCount, newCount + occurrences)
    }
}

internal class NValueState(val counts: MutableLongIntMap, var distinctCount: Int)

internal fun NValue.distance(distinct: Int, target: Long): Long = when (mode) {
    NValue.Mode.Eq -> saturatedDistance(distinct.toLong(), target)
    NValue.Mode.AtLeast -> if (target > distinct) saturatedDistance(target, distinct.toLong()) else 0L
    NValue.Mode.AtMost -> if (distinct > target) saturatedDistance(distinct.toLong(), target) else 0L
}
