package com.eignex.klause.factor.global

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.global.internals.countPresentOccurrences
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.ceilingOrNull
import com.eignex.klause.ir.floorOrNull
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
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
        val counts = MutableLongIntMap()
        var distinct = 0
        for (i in xs.indices) {
            if (!presentNvInvFn(state, i)) continue
            val value = state.assignment.intValue(xs[i])
            val prev = counts.getOrDefault(value, 0)
            counts.put(value, prev + 1)
            if (prev == 0 && value !in exceptValues) distinct++
        }
        state.refPayload[factorId] = NValueState(counts, distinct)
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
        return compressViolation(nvDegree(newDistinct, newN), state.violationSoftCap) -
            compressViolation(before, state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val s = state.refPayload[factorId] as NValueState
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return 0
        val nBefore = if (intVar == n) oldValue else state.assignment.intValue(n)
        val beforeDeg = nvDegree(s.distinctCount, nBefore)
        val occurrences = countPresentOccurrences(xs, intVar, state) { st, i -> presentNvInvFn(st, i) }
        if (occurrences > 0) {
            val oldCount = s.counts.getOrDefault(oldValue, 0)
            val after = oldCount - occurrences
            if (after == 0) {
                s.counts.remove(oldValue)
                if (oldValue !in exceptValues) s.distinctCount--
            } else {
                s.counts.put(oldValue, after)
            }
            val newCount = s.counts.getOrDefault(cur, 0)
            if (newCount == 0 && cur !in exceptValues) s.distinctCount++
            s.counts.put(cur, newCount + occurrences)
        }
        val afterDeg = nvDegree(s.distinctCount, state.assignment.intValue(n))
        return compressViolation(afterDeg, state.violationSoftCap) -
            compressViolation(beforeDeg, state.violationSoftCap)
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
            val cntBefore = s.counts.getOrDefault(value, 0)
            val cntAfter = cntBefore + delta
            if (cntBefore == 0 && cntAfter > 0 && value !in exceptValues) distinct++
            if (cntBefore > 0 && cntAfter == 0 && value !in exceptValues) distinct--
        }
        return compressViolation(nvDegree(distinct, nVal), state.violationSoftCap) -
            compressViolation(before, state.violationSoftCap)
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as NValueState
        val nVal = state.assignment.intValue(n)
        val beforeDeg = nvDegree(s.distinctCount, nVal)
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val nowP = presentNvInvFn(state, i)
            val value = state.assignment.intValue(xs[i])
            if (nowP) {
                val before = s.counts.getOrDefault(value, 0)
                if (before == 0 && value !in exceptValues) s.distinctCount++
                s.counts.put(value, before + 1)
            } else {
                if (!s.counts.containsKey(value)) error("nvalue: absent flip without prior count")
                val after = s.counts.getOrDefault(value, 0) - 1
                if (after == 0) {
                    s.counts.remove(value)
                    if (value !in exceptValues) s.distinctCount--
                } else {
                    s.counts.put(value, after)
                }
            }
        }
        val afterDeg = nvDegree(s.distinctCount, state.assignment.intValue(n))
        return compressViolation(afterDeg, state.violationSoftCap) -
            compressViolation(beforeDeg, state.violationSoftCap)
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
            for (i in xs.indices) {
                if (!presentNvInvFn(state, i)) continue
                val cur = state.assignment.intValue(xs[i])
                if (cur !in exceptValues && s.counts.getOrDefault(cur, 0) <= 1) continue
                val d = state.rootDomains[xs[i]]
                var pick: Long? = null
                d.forEachCandidate(state.rng) {
                    if (pick == null && it != cur && it !in exceptValues && s.counts.getOrDefault(it, 0) == 0) pick = it
                }
                val p = pick
                if (p != null) sink.addChannelingIntSet(state, xs[i], p)
            }
        }
        if (needDecrease) {
            for (i in xs.indices) {
                if (!presentNvInvFn(state, i)) continue
                val cur = state.assignment.intValue(xs[i])
                if (cur in exceptValues || s.counts.getOrDefault(cur, 0) > 1) continue
                val d = state.rootDomains[xs[i]]
                var pick: Long? = null
                d.forEachCandidate(state.rng) {
                    if (pick == null && it != cur && (it in exceptValues || s.counts.getOrDefault(it, 0) > 0)) pick = it
                }
                val p = pick
                if (p != null) sink.addChannelingIntSet(state, xs[i], p)
            }
            if (state.violated.size == 1) {
                eliminationMoves.propose(state, factorId, s.distinctCount, sink, allowRepairChain = false)
            }
        }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        val s = state.refPayload[factorId] as NValueState
        var emitted = 0
        var attempts = 0
        while (emitted < STRUCTURED_MOVE_CAP && attempts < STRUCTURED_MOVE_CAP * MOVE_ATTEMPT_STRIDE) {
            attempts++
            val i = state.rng.nextInt(xs.size)
            if (!presentNvInvFn(state, i)) continue
            val v = state.assignment.intValue(xs[i])
            var occ = 0
            for (j in xs.indices) if (xs[j] == xs[i] && presentNvInvFn(state, j)) occ++
            val cv = s.counts.getOrDefault(v, 0)
            val vDies = v !in exceptValues && cv - occ == 0
            val d = state.rootDomains[xs[i]]
            var pick: Long? = null
            var seen = 0
            d.forEachCandidate(state.rng) { w ->
                if (w != v) {
                    val wBorn = w !in exceptValues && s.counts.getOrDefault(w, 0) == 0
                    if (vDies == wBorn && (xs[i] != n || nvDegree(s.distinctCount, w) == 0L)) {
                        seen++
                        if (state.rng.nextInt(seen) == 0) pick = w
                    }
                }
            }
            sink.addChannelingIntSet(state, xs[i], pick ?: continue)
            emitted++
        }
        eliminationMoves.propose(state, factorId, s.distinctCount, sink)
    }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        for (i in xs.indices) {
            if (!presentNvInvFn(state, i)) continue
            if (state.assumptions.isFrozenInt(xs[i])) continue
            state.assignment.setInt(xs[i], state.rootDomains[xs[i]].min)
        }
        val seen = LongHashSet()
        for (i in xs.indices) {
            val value = state.assignment.intValue(xs[i])
            if (presentNvInvFn(state, i) && value !in exceptValues) seen.add(value)
        }
        val distinct = seen.size
        val nDom = state.rootDomains[n]
        val target = when (mode) {
            NValue.Mode.Eq -> distinct.toLong()
            NValue.Mode.AtLeast -> largestInDomainAtMost(nDom, distinct) ?: return false
            NValue.Mode.AtMost -> smallestInDomainAtLeast(nDom, distinct) ?: return false
        }
        if (state.assumptions.isFrozenInt(n)) return nvDegree(distinct, state.assignment.intValue(n)) == 0L
        if (target !in nDom) return false
        state.assignment.setInt(n, target)
        if (xs.none { it == n }) return true
        val updated = LongHashSet()
        for (i in xs.indices) {
            val value = state.assignment.intValue(xs[i])
            if (presentNvInvFn(state, i) && value !in exceptValues) updated.add(value)
        }
        return nvDegree(updated.size, target) == 0L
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
        var distinct = s.distinctCount
        val oldCount = s.counts.getOrDefault(old, 0)
        if (oldCount - occurrences == 0 && old !in exceptValues) distinct--
        val newCount = s.counts.getOrDefault(newValue, 0)
        if (newCount == 0 && newValue !in exceptValues) distinct++
        return distinct
    }

    private fun largestInDomainAtMost(d: IntDomain, bound: Int): Long? = d.floorOrNull(bound.toLong())

    private fun smallestInDomainAtLeast(d: IntDomain, bound: Int): Long? = d.ceilingOrNull(bound.toLong())

    companion object {
        const val STRUCTURED_MOVE_CAP: Int = 4
        const val MOVE_ATTEMPT_STRIDE: Int = 6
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
