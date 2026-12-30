package com.eignex.klause.localsearch.factor.global

import com.eignex.klause.factor.global.ALL_DIFFERENT_MAX_REPAIR_SWAPS
import com.eignex.klause.factor.global.ALL_DIFFERENT_REPAIR_TARGETS
import com.eignex.klause.factor.global.GLOBAL_MOVE_ATTEMPT_STRIDE
import com.eignex.klause.factor.global.GLOBAL_STRUCTURED_MOVE_CAP
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.ValueSample
import com.eignex.klause.localsearch.factor.CountedInvariant
import com.eignex.klause.localsearch.factor.global.internals.countPresentOccurrences
import com.eignex.klause.localsearch.factor.global.internals.proposeRandomSwaps
import com.eignex.klause.localsearch.factor.violationChange
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.klause.solution.Move
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.IntIntMap
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.LongHashSet
import com.eignex.util.collections.MutableLongIntMap

internal class AllDifferentInvariant(
    private val vars: IntArray,
    private val presents: IntArray,
    private val exceptValues: LongHashSet,
    private val occurrencesByVar: IntIntMap,
    private val presentInvFn: (LocalSearchState, Int) -> Boolean,
) : CountedInvariant() {
    // The swap limit makes the first occurrence order significant.
    private val swapHolders = if (occurrencesByVar.size == vars.size) vars else vars.distinct().toIntArray()
    private val plainPair = vars.size == 2 && vars[0] != vars[1] && presents.isEmpty() && exceptValues.isEmpty()

    private fun pairExcess(state: LocalSearchState): Int =
        if (state.assignment.intValue(vars[0]) == state.assignment.intValue(vars[1])) 1 else 0

    override fun initialize(state: LocalSearchState, factorId: Int) {
        if (plainPair) {
            state.intPayload[factorId] = pairExcess(state)
            return
        }
        val counts = MutableLongIntMap()
        var excess = 0
        for (i in vars.indices) {
            if (!presentInvFn(state, i)) continue
            val value = state.assignment.intValue(vars[i])
            if (value in exceptValues) continue
            if (counts.addTo(value, 1) >= 2) excess++
        }
        state.intPayload[factorId] = excess
        state.refPayload[factorId] = counts
    }

    private fun countsOf(state: LocalSearchState, factorId: Int) = state.refPayload[factorId] as MutableLongIntMap

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        if (plainPair) {
            val other = when (intVar) {
                vars[0] -> vars[1]
                vars[1] -> vars[0]
                else -> return 0
            }
            val after = if (newValue == state.assignment.intValue(other)) 1 else 0
            return after - state.intPayload[factorId]
        }
        val counts = countsOf(state, factorId)
        val old = state.assignment.intValue(intVar)
        if (old == newValue) return 0
        val n = presentOccurrences(state, intVar)
        if (n == 0) return 0
        var rawDelta = 0
        if (old !in exceptValues) {
            val oldCount = counts.getOrDefault(old, 0)
            rawDelta += excessOf(oldCount - n) - excessOf(oldCount)
        }
        if (newValue !in exceptValues) {
            val newCount = counts.getOrDefault(newValue, 0)
            rawDelta += excessOf(newCount + n) - excessOf(newCount)
        }
        val excess = state.intPayload[factorId]
        return state.violationChange(before = excess.toLong(), after = (excess + rawDelta).toLong())
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long) {
        if (plainPair) {
            state.intPayload[factorId] = pairExcess(state)
            return
        }
        val counts = countsOf(state, factorId)
        val cur = state.assignment.intValue(intVar)
        if (cur == oldValue) return
        val n = presentOccurrences(state, intVar)
        if (n == 0) return
        if (oldValue !in exceptValues) state.intPayload[factorId] += adjustExcess(counts, oldValue, -n)
        if (cur !in exceptValues) state.intPayload[factorId] += adjustExcess(counts, cur, n)
    }

    override fun deltaIfBoolFlipped(state: LocalSearchState, factorId: Int, boolVar: Int): Int {
        if (presents.isEmpty()) return 0
        val counts = countsOf(state, factorId)
        val touchedVal = LongArrayList()
        val touchedDelta = IntArrayList()
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val value = state.assignment.intValue(vars[i])
            if (value in exceptValues) continue
            val wasP = presentInvFn(state, i)
            val delta = if (wasP) -1 else +1
            touchedVal.add(value)
            touchedDelta.add(delta)
        }
        var excessDelta = 0
        for (k in 0 until touchedVal.size) excessDelta += adjustExcess(counts, touchedVal[k], touchedDelta[k])
        for (k in touchedVal.size - 1 downTo 0) adjustExcess(counts, touchedVal[k], -touchedDelta[k])
        val excess = state.intPayload[factorId]
        return state.violationChange(before = excess.toLong(), after = (excess + excessDelta).toLong())
    }

    override fun applyBoolFlip(state: LocalSearchState, factorId: Int, boolVar: Int) {
        if (presents.isEmpty()) return
        val counts = countsOf(state, factorId)
        for (i in presents.indices) {
            if (Lit.variable(presents[i]) != boolVar) continue
            val value = state.assignment.intValue(vars[i])
            if (value in exceptValues) continue
            state.intPayload[factorId] += adjustExcess(counts, value, if (presentInvFn(state, i)) +1 else -1)
        }
    }

    override val providesImplicitNeighbourhood: Boolean get() = true

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val counts = if (plainPair) null else countsOf(state, factorId)
        // Collect the duplicated values and scan them value-ascending, so the reservoir pick draws
        // from the rng in a stable order (the count map's iteration order is unspecified).
        val dupValues = LongArrayList()
        // A violated pair has just one duplicate and no other occupied value.
        if (counts == null) {
            dupValues.add(state.assignment.intValue(vars[0]))
        } else {
            counts.forEach { v, count -> if (count > 1) dupValues.add(v) }
        }
        if (dupValues.isEmpty()) return
        dupValues.sort()
        var value = 0L
        var seenDups = 0
        for (k in 0 until dupValues.size) {
            seenDups++
            if (state.rng.nextInt(seenDups) == 0) value = dupValues[k]
        }
        var occupant = -1
        var seenOccupants = 0
        for (i in vars.indices) {
            val v = vars[i]
            if (state.assignment.intValue(v) != value) continue
            if (!presentInvFn(state, i)) continue
            seenOccupants++
            if (state.rng.nextInt(seenOccupants) == 0) occupant = v
        }
        if (occupant == -1) return
        val d = state.rootDomains[occupant]
        val targets = ValueSample(ALL_DIFFERENT_REPAIR_TARGETS, state.rng)
        d.forEachCandidate(state) { target ->
            if (target != value && (counts == null || counts.getOrDefault(target, 0) == 0)) targets.offer(target)
        }
        if (targets.propose(state, occupant, sink)) return
        var swapsAdded = 0
        for (holder in swapHolders) {
            if (swapsAdded >= ALL_DIFFERENT_MAX_REPAIR_SWAPS) break
            val wLong = state.assignment.intValue(holder)
            if (wLong == value || wLong !in d || counts?.getOrDefault(wLong, 0) != 1) continue
            if (holder == occupant) continue
            val hd = state.rootDomains[holder]
            if (value !in hd) continue
            sink.addCompound(listOf(Move.IntSet(occupant, wLong), Move.IntSet(holder, value)))
            swapsAdded++
        }
        if (swapsAdded == 0) sink.addNeighbourSteps(state, occupant)
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        proposeRandomSwaps(state, vars, sink, GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) { s, idx ->
            presentInvFn(s, idx)
        }
    }

    private fun excessOf(count: Int): Int = if (count > 1) count - 1 else 0

    private fun presentOccurrences(state: LocalSearchState, intVar: Int): Int {
        if (presents.isEmpty()) return occurrencesByVar[intVar]
        return countPresentOccurrences(vars, intVar, state) { s, i -> presentInvFn(s, i) }
    }

    private fun adjustExcess(counts: MutableLongIntMap, value: Long, delta: Int): Int {
        val before = counts.getOrDefault(value, 0)
        val after = before + delta
        if (after == 0) counts.remove(value) else counts.put(value, after)
        return excessOf(after) - excessOf(before)
    }

    companion object {
        val NO_EXCEPT = LongHashSet()
    }
}
