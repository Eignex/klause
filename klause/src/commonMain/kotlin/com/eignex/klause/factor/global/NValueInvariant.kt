package com.eignex.klause.factor.global

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.global.internals.countPresentOccurrences
import com.eignex.klause.factor.violationChange
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.attemptMoves
import com.eignex.klause.localsearch.firstCandidate
import com.eignex.klause.localsearch.randomCandidate
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

internal class NValueInvariant(
    private val n: Int,
    private val xs: IntArray,
    private val mode: NValue.Mode,
    private val presents: IntArray,
    private val exceptValues: Set<Long>,
    private val presentNvInvFn: (LocalSearchState, Int) -> Boolean,
) : Invariant {
    private val eliminationMoves = NValueEliminationMoves(n, xs, mode, presents, exceptValues, presentNvInvFn)

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val s = NValueState(MutableLongIntMap(), 0)
        for (i in xs.indices) {
            if (presentNvInvFn(state, i)) count(s, state.assignment.intValue(xs[i]), 1)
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
        return nvDegree(s.distinctCount, state.assignment.intValue(n)) > 0L
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val s = state.refPayload[factorId] as NValueState
        val raw = nvDegree(s.distinctCount, state.assignment.intValue(n))
        return compressViolation(raw, state.violationSoftCap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val before = nvDegree(s.distinctCount, state.assignment.intValue(n))
        val newDistinct = simulateDistinct(state, s, intVar, newValue)
        val newN = if (intVar == n) newValue else state.assignment.intValue(n)
        return state.violationChange(before = before, after = nvDegree(newDistinct, newN))
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return 0
        val nBefore = if (intVar == n) oldValue else state.assignment.intValue(n)
        val beforeDeg = nvDegree(s.distinctCount, nBefore)
        val occurrences = countPresentOccurrences(xs, intVar, state) { st, i -> presentNvInvFn(st, i) }
        if (occurrences > 0) {
            count(s, oldValue, -occurrences)
            count(s, cur, occurrences)
        }
        val afterDeg = nvDegree(s.distinctCount, state.assignment.intValue(n))
        return state.violationChange(before = beforeDeg, after = afterDeg)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val before = nvDegree(s.distinctCount, nVal)
        var distinct = s.distinctCount
        val touched = MutableLongIntMap()
        for (i in presents.indices) {
            state.checkScoringWork()
            if (Lit.variable(presents[i]) != boolVar) continue
            val wasP = presentNvInvFn(state, i)
            val value = state.assignment.intValue(xs[i])
            touched.addTo(value, if (wasP) -1 else 1)
        }
        touched.forEach { value, delta ->
            val present = s.counts.getOrDefault(value, 0)
            distinct += distinctChange(value, present, present + delta)
        }
        return state.violationChange(before = before, after = nvDegree(distinct, nVal))
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val beforeDeg = nvDegree(s.distinctCount, nVal)
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            count(s, state.assignment.intValue(xs[i]), if (presentNvInvFn(state, i)) 1 else -1)
        }
        val afterDeg = nvDegree(s.distinctCount, state.assignment.intValue(n))
        return state.violationChange(before = beforeDeg, after = afterDeg)
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val s = state.refPayload[factorId] as NValueState
        val nv = state.assignment.intValue(n)
        val nDom = state.rootDomains[n]
        if (s.distinctCount.toLong() in nDom) sink.addChannelingIntSet(state, n, s.distinctCount.toLong())
        val needIncrease = when (mode) {
            NValue.Mode.Eq -> nv > s.distinctCount
            NValue.Mode.AtLeast -> true
            NValue.Mode.AtMost -> false
        }
        val needDecrease = when (mode) {
            NValue.Mode.Eq -> nv < s.distinctCount
            NValue.Mode.AtLeast -> false
            NValue.Mode.AtMost -> true
        }
        if (!needIncrease && !needDecrease) return
        if (needIncrease) {
            proposeFirst(state, sink, { it in exceptValues || s.counts.getOrDefault(it, 0) > 1 }) {
                it !in exceptValues && s.counts.getOrDefault(it, 0) == 0
            }
        }
        if (needDecrease) {
            proposeDecrease(state, s, sink)
            if (state.violated.size == 1) {
                eliminationMoves.propose(state, factorId, s.distinctCount, sink, allowRepairChain = false)
            }
        }
    }

    // Offers each input whose value `leaves` admits the first other value `enters` admits.
    private inline fun proposeFirst(
        state: LocalSearchState,
        sink: MoveSink,
        leaves: (Long) -> Boolean,
        enters: (Long) -> Boolean,
    ) {
        for (i in xs.indices) {
            state.checkScoringWork()
            if (!presentNvInvFn(state, i)) continue
            val cur = state.assignment.intValue(xs[i])
            if (!leaves(cur)) continue
            val pick = state.rootDomains[xs[i]].firstCandidate(state) { it != cur && enters(it) }
            if (pick != null) sink.addChannelingIntSet(state, xs[i], pick)
        }
    }

    // Decreasing the distinct count targets an already-present or excepted value, so check those sets directly
    // rather than scanning a wide integer domain.
    private fun proposeDecrease(state: LocalSearchState, s: NValueState, sink: MoveSink) {
        for (i in xs.indices) {
            state.checkScoringWork()
            if (!presentNvInvFn(state, i)) continue
            val cur = state.assignment.intValue(xs[i])
            if (cur in exceptValues || s.counts.getOrDefault(cur, 0) > 1) continue
            val pick = firstOccupiedOrExcept(state, s, state.rootDomains[xs[i]], cur)
            if (pick != null) sink.addChannelingIntSet(state, xs[i], pick)
        }
    }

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
            if (variable == n && nvDegree(s.distinctCount, w) != 0L) return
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
            if (!presentNvInvFn(state, i)) return@attemptMoves false
            val v = state.assignment.intValue(xs[i])
            var occ = 0
            for (j in xs.indices) if (xs[j] == xs[i] && presentNvInvFn(state, j)) occ++
            val cv = s.counts.getOrDefault(v, 0)
            val vDies = v !in exceptValues && cv - occ == 0
            val dom = state.rootDomains[xs[i]]
            val pick = if (vDies) {
                dom.randomCandidate(state) { w ->
                    w != v && w !in exceptValues && s.counts.getOrDefault(w, 0) == 0 &&
                        (xs[i] != n || nvDegree(s.distinctCount, w) == 0L)
                }
            } else {
                randomOccupiedOrExcept(state, s, dom, xs[i], v)
            }
            sink.addChannelingIntSet(state, xs[i], pick ?: return@attemptMoves false)
            true
        }
        eliminationMoves.propose(state, factorId, s.distinctCount, sink)
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        for (i in xs.indices) {
            if (!presentNvInvFn(state, i)) continue
            if (state.assumptions.isFrozenInt(xs[i])) continue
            state.assignment.setInt(xs[i], state.rootDomains[xs[i]].min)
        }
        val distinct = distinctValues(state)
        val nDom = state.rootDomains[n]
        val target = when (mode) {
            NValue.Mode.Eq -> distinct.toLong()
            NValue.Mode.AtLeast -> nDom.floorOrNull(distinct.toLong()) ?: return false
            NValue.Mode.AtMost -> nDom.ceilingOrNull(distinct.toLong()) ?: return false
        }
        if (state.assumptions.isFrozenInt(n)) return nvDegree(distinct, state.assignment.intValue(n)) == 0L
        if (target !in nDom) return false
        state.assignment.setInt(n, target)
        if (xs.none { it == n }) return true
        return nvDegree(distinctValues(state), target) == 0L
    }

    private fun distinctValues(state: LocalSearchState): Int {
        val seen = LongHashSet()
        for (i in xs.indices) {
            val value = state.assignment.intValue(xs[i])
            if (presentNvInvFn(state, i) && value !in exceptValues) seen.add(value)
        }
        return seen.size
    }

    fun nvDegree(distinct: Int, nVal: Long): Long = nValueDistance(mode, distinct.toLong(), nVal)

    private fun simulateDistinct(state: LocalSearchState, s: NValueState, intVar: Int, newValue: Long): Int {
        var occurrences = 0
        for (i in xs.indices) {
            state.checkScoringWork()
            if (xs[i] == intVar && presentNvInvFn(state, i)) occurrences++
        }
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

private fun nValueDistance(mode: NValue.Mode, distinct: Long, target: Long): Long = when (mode) {
    NValue.Mode.Eq -> saturatedAbsDiff(distinct, target)
    NValue.Mode.AtLeast -> if (target > distinct) saturatedAbsDiff(target, distinct) else 0L
    NValue.Mode.AtMost -> if (distinct > target) saturatedAbsDiff(distinct, target) else 0L
}

private fun saturatedAbsDiff(a: Long, b: Long): Long {
    val diff = if (a >= b) (a - b).toULong() else (b - a).toULong()
    return if (diff >= Long.MAX_VALUE.toULong()) Long.MAX_VALUE else diff.toLong()
}
