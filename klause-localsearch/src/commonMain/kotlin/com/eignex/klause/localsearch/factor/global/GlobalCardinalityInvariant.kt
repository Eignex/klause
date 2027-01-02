package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.GCC_SLACK_TARGETS
import com.eignex.klause.factor.global.GlobalCardinality
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.OptionalPresence.isPresentInAssignment
import com.eignex.klause.localsearch.ValueSample
import com.eignex.klause.localsearch.factor.compressViolation
import com.eignex.klause.localsearch.factor.global.internals.countPresentOccurrences
import com.eignex.klause.localsearch.factor.global.internals.forEachPresenceChange
import com.eignex.klause.localsearch.factor.global.internals.proposeRandomSwaps
import com.eignex.klause.localsearch.firstCandidate
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedDistance

internal class GlobalCardinalityInvariant(private val factor: GlobalCardinality) : Invariant {
    private val xs = factor.xs
    private val presents = factor.presents

    // Duplicate cover entries constrain the same multiplicity; each original count relation reads that tally.
    private val coverGroups = factor.coverGroups
    private val cover = coverGroups.values
    private val coverIndexByValue = coverGroups.indexByValue

    private fun IntArray.adjust(value: Long, delta: Int) {
        val index = coverIndexByValue.getOrDefault(value, -1)
        if (index >= 0) this[index] += delta
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val counts = IntArray(cover.size)
        for (i in xs.indices) {
            if (isPresentInAssignment(presents, i, state)) counts.adjust(state.assignment.intValue(xs[i]), 1)
        }
        state.refPayload[factorId] = counts
    }

    private fun LocalSearchState.counts(factorId: Int): IntArray = refPayload[factorId] as IntArray

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        rawDegree(state, state.counts(factorId)) > 0L

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(rawDegree(state, state.counts(factorId)), state.violationSoftCap)

    private fun IntArray.move(state: LocalSearchState, intVar: Int, old: Long, new: Long) {
        if (old == new) return
        val occurrences = state.countPresentOccurrences(xs, presents, intVar)
        if (occurrences == 0) return
        adjust(old, -occurrences)
        adjust(new, occurrences)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val sim = state.counts(factorId).copyOf()
        sim.move(state, intVar, state.assignment.intValue(intVar), newValue)
        val after = rawDegree(state, sim, ovVar = intVar, ovVal = newValue)
        return compressViolation(after, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        state.counts(factorId).move(state, intVar, oldValue, state.assignment.intValue(intVar))
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val sim = state.counts(factorId).copyOf()
        state.forEachPresenceChange(xs, presents, boolVar, applying = false) { value, delta ->
            sim.adjust(value, delta)
        }
        val after = rawDegree(state, sim, flipVar = boolVar)
        return compressViolation(after, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        if (presents.isEmpty()) return
        val counts = state.counts(factorId)
        state.forEachPresenceChange(xs, presents, boolVar, applying = true) { value, delta ->
            counts.adjust(value, delta)
        }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val counts = state.counts(factorId)
        val cvs = factor.countVars
        val upperCounts = LongArray(cover.size) { Long.MAX_VALUE }
        for (entry in factor.cover.indices) {
            val k = coverGroups.groupOf(entry)
            val upper = if (cvs != null) {
                val cv = cvs[entry]
                val count = counts[k].toLong()
                val current = state.assignment.intValue(cv)
                if (current != count && count in state.rootDomains[cv]) sink.addChannelingIntSet(state, cv, count)
                current
            } else {
                requireNotNull(factor.countHigh)[entry].toLong()
            }
            upperCounts[k] = minOf(upperCounts[k], upper)
        }
        for (entry in factor.cover.indices) {
            val k = coverGroups.groupOf(entry)
            val coverVal = cover[k]
            val count = counts[k].toLong()
            val lower = if (cvs != null) state.assignment.intValue(cvs[entry])
            else requireNotNull(factor.countLow)[entry].toLong()
            val upper = if (cvs != null) lower else requireNotNull(factor.countHigh)[entry].toLong()
            if (count in lower..upper) continue
            if (count < lower) {
                for (i in xs.indices) {
                    if (!isPresentInAssignment(presents, i, state)) continue
                    val cur = state.assignment.intValue(xs[i])
                    if (cur != coverVal && coverVal in state.rootDomains[xs[i]]) {
                        sink.addChannelingIntSet(state, xs[i], coverVal)
                    }
                }
            } else {
                proposeOverCountRepairs(state, counts, upperCounts, k, sink)
            }
        }
        if (factor.closed) {
            for (i in xs.indices) {
                if (!isPresentInAssignment(presents, i, state)) continue
                val cur = state.assignment.intValue(xs[i])
                if (coverIndexByValue.containsKey(cur)) continue
                val d = state.rootDomains[xs[i]]
                for (cv in cover) {
                    if (cv in d && cv != cur) {
                        sink.addChannelingIntSet(state, xs[i], cv)
                        break
                    }
                }
            }
        }
    }

    // When the upper bounds are tight, moving a holder of the over-count value onto a value that is
    // already at its bound only shifts the excess, so the holder is offered the values with slack.
    private fun proposeOverCountRepairs(
        state: LocalSearchState,
        counts: IntArray,
        upperCounts: LongArray,
        over: Int,
        sink: MoveSink,
    ) {
        val coverVal = cover[over]
        val slack = LongArrayList()
        for (j in cover.indices) if (j != over && counts[j] < upperCounts[j]) slack.add(cover[j])
        val targets = ValueSample(GCC_SLACK_TARGETS, state.rng)
        for (i in xs.indices) {
            if (!isPresentInAssignment(presents, i, state)) continue
            if (state.assignment.intValue(xs[i]) != coverVal) continue
            val d = state.rootDomains[xs[i]]
            targets.clear()
            for (k in 0 until slack.size) if (slack[k] in d) targets.offer(slack[k])
            if (targets.propose(state, xs[i], sink)) continue
            val fallback = outsideCoverValue(state, d)
                ?: d.firstCandidate(state) { it != coverVal }
            if (fallback != null) sink.addChannelingIntSet(state, xs[i], fallback)
        }
    }

    // An open cover leaves values outside it uncounted, so they absorb a holder without any bound.
    private fun outsideCoverValue(state: LocalSearchState, d: IntDomain): Long? {
        if (factor.closed) return null
        return d.firstCandidate(state) { !coverIndexByValue.containsKey(it) }
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) =
        proposeRandomSwaps(state, xs, sink, presents)

    private fun countsDegree(state: LocalSearchState, simCounts: IntArray, ovVar: Int, ovVal: Long): Long {
        val cvArr = factor.countVars
        var deg = 0L
        for (entry in factor.cover.indices) {
            val cnt = simCounts[coverGroups.groupOf(entry)]
            if (cvArr != null) {
                val expected = if (cvArr[entry] == ovVar) ovVal else state.assignment.intValue(cvArr[entry])
                deg = saturatedAdd(deg, saturatedDistance(expected, cnt.toLong()))
            } else {
                val lo = requireNotNull(factor.countLow)[entry]
                val hi = requireNotNull(factor.countHigh)[entry]
                if (cnt < lo) {
                    deg += lo.toLong() - cnt
                } else if (cnt > hi) {
                    deg += cnt.toLong() - hi
                }
            }
        }
        return deg
    }

    private fun closedDegree(state: LocalSearchState, ovVar: Int, ovVal: Long, flipVar: Int): Long {
        if (!factor.closed) return 0L
        var deg = 0L
        for (i in xs.indices) {
            val controlled = flipVar >= 0 && presents.isNotEmpty() && Lit.variable(presents[i]) == flipVar
            if (isPresentInAssignment(presents, i, state) == controlled) continue
            val v = if (xs[i] == ovVar) ovVal else state.assignment.intValue(xs[i])
            if (!coverIndexByValue.containsKey(v)) deg++
        }
        return deg
    }

    private fun rawDegree(
        state: LocalSearchState,
        simCounts: IntArray,
        ovVar: Int = -1,
        ovVal: Long = 0L,
        flipVar: Int = -1,
    ): Long = saturatedAdd(countsDegree(state, simCounts, ovVar, ovVal), closedDegree(state, ovVar, ovVal, flipVar))
}
