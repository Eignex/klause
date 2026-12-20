package com.eignex.klause.factor.global

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.global.internals.GccCover
import com.eignex.klause.factor.global.internals.GccState
import com.eignex.klause.factor.global.internals.countPresentOccurrences
import com.eignex.klause.factor.global.internals.proposeRandomRotations
import com.eignex.klause.factor.global.internals.proposeRandomSwaps
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.LongArrayList
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedDistance

internal class GlobalCardinalityInvariant(
    private val xs: IntArray,
    private val coverEntries: LongArray,
    private val coverGroups: GccCover,
    private val countVars: IntArray?,
    private val countLow: IntArray?,
    private val countHigh: IntArray?,
    private val closed: Boolean,
    private val presents: IntArray,
    private val presentGccInvFn: (LocalSearchState, Int) -> Boolean,
) : Invariant {

    // Duplicate cover entries constrain the same multiplicity; each original count relation reads that tally.
    private val cover = coverGroups.values
    private val coverIndexByValue = coverGroups.indexByValue

    override fun initialize(state: LocalSearchState, factorId: Int) {
        val counts = IntArray(cover.size)
        countOccurrences(state, counts)
        state.refPayload[factorId] = GccState(counts)
    }

    private fun countOccurrences(state: LocalSearchState, counts: IntArray) {
        for (i in xs.indices) {
            if (!presentGccInvFn(state, i)) continue
            val value = state.assignment.intValue(xs[i])
            val idx = coverIndexByValue.getOrDefault(value, -1)
            if (idx < 0) continue
            counts[idx]++
        }
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean {
        val s = state.refPayload[factorId] as GccState
        return rawDegree(state, s.counts, ovVar = -1, ovVal = 0L) > 0L
    }

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int {
        val s = state.refPayload[factorId] as GccState
        return compressViolation(rawDegree(state, s.counts, ovVar = -1, ovVal = 0L), state.violationSoftCap)
    }

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val s = state.refPayload[factorId] as GccState
        val sim = s.counts.copyOf()
        val occurrencesInXs = countPresentOccurrences(xs, intVar, state) { s, i -> presentGccInvFn(s, i) }
        if (occurrencesInXs > 0) {
            val old = state.assignment.intValue(intVar)
            val oldIdx = coverIndexByValue.getOrDefault(old, -1)
            if (oldIdx >= 0) sim[oldIdx] -= occurrencesInXs
            val newIdx = coverIndexByValue.getOrDefault(newValue, -1)
            if (newIdx >= 0) sim[newIdx] += occurrencesInXs
        }
        val after = rawDegree(state, sim, ovVar = intVar, ovVal = newValue)
        return compressViolation(after, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val s = state.refPayload[factorId] as GccState
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return 0
        val beforeDeg = state.factorDegree[factorId]
        val occurrencesInXs = countPresentOccurrences(xs, intVar, state) { s, i -> presentGccInvFn(s, i) }
        if (occurrencesInXs > 0) {
            val oldIdx = coverIndexByValue.getOrDefault(oldValue, -1)
            if (oldIdx >= 0) s.counts[oldIdx] -= occurrencesInXs
            val curIdx = coverIndexByValue.getOrDefault(cur, -1)
            if (curIdx >= 0) s.counts[curIdx] += occurrencesInXs
        }
        val afterDeg = rawDegree(state, s.counts, ovVar = -1, ovVal = 0L)
        return compressViolation(afterDeg, state.violationSoftCap) - beforeDeg
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as GccState
        val sim = s.counts.copyOf()
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val wasP = presentGccInvFn(state, i)
            val coverIdx = coverIndexByValue.getOrDefault(state.assignment.intValue(xs[i]), -1)
            if (coverIdx < 0) continue
            sim[coverIdx] += if (wasP) -1 else +1
        }
        val after = saturatedAdd(
            countsDegree(state, sim, ovVar = -1, ovVal = 0L),
            closedDegree(state, ovVar = -1, ovVal = 0L, flipVar = boolVar),
        )
        return compressViolation(after, state.violationSoftCap) - state.factorDegree[factorId]
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val s = state.refPayload[factorId] as GccState
        val beforeDeg = state.factorDegree[factorId]
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val nowP = presentGccInvFn(state, i)
            val coverIdx = coverIndexByValue.getOrDefault(state.assignment.intValue(xs[i]), -1)
            if (coverIdx < 0) continue
            s.counts[coverIdx] += if (nowP) +1 else -1
        }
        val afterDeg = rawDegree(state, s.counts, ovVar = -1, ovVal = 0L)
        return compressViolation(afterDeg, state.violationSoftCap) - beforeDeg
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val s = state.refPayload[factorId] as GccState
        val cvs = countVars
        if (cvs != null) {
            for (entry in cvs.indices) {
                val cv = cvs[entry]
                val occurrenceCount = s.counts[coverGroups.groupOf(entry)].toLong()
                val cur = state.assignment.intValue(cv)
                if (cur != occurrenceCount && occurrenceCount in state.rootDomains[cv]) {
                    sink.addChannelingIntSet(state, cv, occurrenceCount)
                }
            }
        }
        val cLow = countLow
        val cHigh = countHigh
        val upperCounts = LongArray(cover.size) { Long.MAX_VALUE }
        for (entry in coverEntries.indices) {
            val k = coverGroups.groupOf(entry)
            upperCounts[k] = minOf(upperCounts[k], upperCount(state, entry))
        }
        for (entry in coverEntries.indices) {
            val k = coverGroups.groupOf(entry)
            val coverVal = cover[k]
            val cnt = s.counts[k]
            val needIncrease: Boolean
            if (cvs != null) {
                val target = state.assignment.intValue(cvs[entry])
                if (cnt.toLong() == target) continue
                needIncrease = cnt < target
            } else {
                checkNotNull(cLow)
                checkNotNull(cHigh)
                if (cnt in cLow[entry]..cHigh[entry]) continue
                needIncrease = cnt < cLow[entry]
            }
            if (needIncrease) {
                for (i in xs.indices) {
                    if (!presentGccInvFn(state, i)) continue
                    val cur = state.assignment.intValue(xs[i])
                    if (cur != coverVal && coverVal in state.rootDomains[xs[i]]) {
                        sink.addChannelingIntSet(state, xs[i], coverVal)
                    }
                }
            } else {
                proposeOverCountRepairs(state, s.counts, upperCounts, k, sink)
            }
        }
        if (closed) {
            for (i in xs.indices) {
                if (!presentGccInvFn(state, i)) continue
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
        val targets = LongArray(MAX_SLACK_TARGETS)
        for (i in xs.indices) {
            if (!presentGccInvFn(state, i)) continue
            if (state.assignment.intValue(xs[i]) != coverVal) continue
            val d = state.rootDomains[xs[i]]
            val filled = sampleAdmissible(state, slack, d, targets)
            if (filled > 0) {
                for (t in 0 until filled) sink.addChannelingIntSet(state, xs[i], targets[t])
                continue
            }
            val fallback = outsideCoverValue(state, d) ?: otherValue(state, d, coverVal)
            if (fallback != null) sink.addChannelingIntSet(state, xs[i], fallback)
        }
    }

    private fun sampleAdmissible(state: LocalSearchState, values: LongArrayList, d: IntDomain, out: LongArray): Int {
        var filled = 0
        var seen = 0
        for (vi in 0 until values.size) {
            val value = values[vi]
            if (value !in d) continue
            seen++
            if (filled < out.size) {
                out[filled++] = value
                continue
            }
            val r = state.rng.nextInt(seen)
            if (r < out.size) out[r] = value
        }
        return filled
    }

    private fun upperCount(state: LocalSearchState, k: Int): Long {
        val cvs = countVars
        return if (cvs != null) state.assignment.intValue(cvs[k]) else requireNotNull(countHigh)[k].toLong()
    }

    // An open cover leaves values outside it uncounted, so they absorb a holder without any bound.
    private fun outsideCoverValue(state: LocalSearchState, d: IntDomain): Long? {
        if (closed) return null
        var pick: Long? = null
        d.forEachCandidate(state.rng) { if (pick == null && !coverIndexByValue.containsKey(it)) pick = it }
        return pick
    }

    private fun otherValue(state: LocalSearchState, d: IntDomain, value: Long): Long? {
        var pick: Long? = null
        d.forEachCandidate(state.rng) { if (pick == null && it != value) pick = it }
        return pick
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) = proposeRandomSwaps(
        state,
        xs,
        sink,
        STRUCTURED_SWAP_CAP,
        SWAP_ATTEMPT_STRIDE,
    ) { s, idx -> presentGccInvFn(s, idx) }

    override fun proposeExtendedStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) =
        proposeRandomRotations(state, xs, sink, STRUCTURED_SWAP_CAP, SWAP_ATTEMPT_STRIDE) { s, idx ->
            presentGccInvFn(s, idx)
        }

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean {
        val counts = IntArray(cover.size)
        val free = IntArrayList()
        for (i in xs.indices) {
            if (!presentGccInvFn(state, i)) continue
            if (state.assumptions.isFrozenInt(xs[i])) {
                val idx = coverIndexByValue.getOrDefault(state.assignment.intValue(xs[i]), -1)
                if (idx >= 0) {
                    counts[idx]++
                } else if (closed) {
                    return false
                }
            } else {
                free.add(i)
            }
        }
        val assigned = BooleanArray(xs.size)
        if (countVars == null) {
            val lo = requireNotNull(coverGroups.lowerBounds)
            val hi = requireNotNull(coverGroups.upperBounds)
            for (k in cover.indices) {
                while (counts[k] < lo[k]) {
                    val pos = takeFreeFor(state, free, assigned, cover[k]) ?: return false
                    state.assignment.setInt(xs[pos], cover[k])
                    counts[k]++
                }
                if (counts[k] > hi[k]) return false
            }
            for (fi in 0 until free.size) {
                val pos = free[fi]
                if (assigned[pos]) continue
                val pick = pickUnderHigh(state, xs[pos], counts, hi) ?: return false
                state.assignment.setInt(xs[pos], pick)
                val idx = coverIndexByValue.getOrDefault(pick, -1)
                if (idx >= 0) counts[idx]++
            }
        } else {
            val cvArr = checkNotNull(countVars)
            for (fi in 0 until free.size) {
                val pos = free[fi]
                val pick = firstCoverInDomain(state, xs[pos])
                    ?: if (closed) return false else firstInDomain(state, xs[pos])
                state.assignment.setInt(xs[pos], pick)
                val idx = coverIndexByValue.getOrDefault(pick, -1)
                if (idx >= 0) counts[idx]++
            }
            for (entry in cvArr.indices) {
                val k = coverGroups.groupOf(entry)
                val cv = cvArr[entry]
                if (state.assumptions.isFrozenInt(cv)) {
                    if (state.assignment.intValue(cv) != counts[k].toLong()) return false
                } else {
                    if (counts[k].toLong() !in state.rootDomains[cv]) return false
                    state.assignment.setInt(cv, counts[k].toLong())
                }
            }
        }
        // A later write to an aliased coordinate can change an occurrence already counted.
        counts.fill(0)
        countOccurrences(state, counts)
        return rawDegree(state, counts, ovVar = -1, ovVal = 0L) == 0L
    }

    private fun takeFreeFor(state: LocalSearchState, free: IntArrayList, assigned: BooleanArray, value: Long): Int? {
        for (fi in 0 until free.size) {
            val pos = free[fi]
            if (assigned[pos]) continue
            if (value in state.rootDomains[xs[pos]]) {
                assigned[pos] = true
                return pos
            }
        }
        return null
    }

    private fun pickUnderHigh(state: LocalSearchState, varId: Int, counts: IntArray, hi: IntArray): Long? {
        val domain = state.rootDomains[varId]
        for (k in cover.indices) {
            if (counts[k] < hi[k] && cover[k] in domain) return cover[k]
        }
        if (closed) return null
        var candidate = domain.min
        while (coverIndexByValue.containsKey(candidate)) {
            if (candidate == domain.max) return null
            candidate = domain.higher(candidate)
        }
        return candidate
    }

    private fun firstCoverInDomain(state: LocalSearchState, varId: Int): Long? {
        val d = state.rootDomains[varId]
        for (cv in cover) if (cv in d) return cv
        return null
    }

    private fun firstInDomain(state: LocalSearchState, varId: Int): Long = state.rootDomains[varId].min

    private fun countsDegree(state: LocalSearchState, simCounts: IntArray, ovVar: Int, ovVal: Long): Long {
        val cvArr = countVars
        var deg = 0L
        for (entry in coverEntries.indices) {
            val cnt = simCounts[coverGroups.groupOf(entry)]
            if (cvArr != null) {
                val expected = if (cvArr[entry] == ovVar) ovVal else state.assignment.intValue(cvArr[entry])
                deg = saturatedAdd(deg, saturatedDistance(expected, cnt.toLong()))
            } else {
                val lo = requireNotNull(countLow)[entry]
                val hi = requireNotNull(countHigh)[entry]
                if (cnt < lo) {
                    deg += lo.toLong() - cnt
                } else if (cnt > hi) {
                    deg += cnt.toLong() - hi
                }
            }
        }
        return deg
    }

    private fun closedDegree(state: LocalSearchState, ovVar: Int, ovVal: Long, flipVar: Int = -1): Long {
        if (!closed) return 0L
        var deg = 0L
        for (i in xs.indices) {
            val controlled = flipVar >= 0 && presents.isNotEmpty() && Lit.variable(presents[i]) == flipVar
            val p = if (controlled) !presentGccInvFn(state, i) else presentGccInvFn(state, i)
            if (!p) continue
            val v = if (xs[i] == ovVar) ovVal else state.assignment.intValue(xs[i])
            if (!coverIndexByValue.containsKey(v)) deg++
        }
        return deg
    }

    private fun rawDegree(state: LocalSearchState, simCounts: IntArray, ovVar: Int, ovVal: Long): Long =
        saturatedAdd(countsDegree(state, simCounts, ovVar, ovVal), closedDegree(state, ovVar, ovVal))

    companion object {
        const val STRUCTURED_SWAP_CAP: Int = 4
        const val SWAP_ATTEMPT_STRIDE: Int = 6
        const val MAX_SLACK_TARGETS: Int = 4
    }
}
