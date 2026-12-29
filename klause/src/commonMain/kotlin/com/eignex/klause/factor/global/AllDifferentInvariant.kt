package com.eignex.klause.factor.global

import com.eignex.klause.factor.CountedInvariant
import com.eignex.klause.factor.global.internals.ReginAugmentScratch
import com.eignex.klause.factor.global.internals.countPresentOccurrences
import com.eignex.klause.factor.global.internals.proposeRandomSwaps
import com.eignex.klause.factor.global.internals.reginTryAugment
import com.eignex.klause.factor.violationChange
import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.ValueSample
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

    override fun seedFeasible(state: LocalSearchState, factorId: Int): Boolean =
        seedGreedy(state) || seedByMatching(state)

    // First-fit; mutates as it goes, and a `false` result is retried by seedByMatching, which
    // overwrites every non-frozen var.
    private fun seedGreedy(state: LocalSearchState): Boolean {
        val used = LongHashSet(vars.size)
        for (i in vars.indices) {
            if (!presentInvFn(state, i)) continue
            val v = vars[i]
            if (!state.assumptions.isFrozenInt(v)) continue
            val value = state.assignment.intValue(v)
            if (value !in exceptValues && !used.add(value)) return false
        }
        for (i in vars.indices) {
            if (!presentInvFn(state, i)) continue
            val v = vars[i]
            if (state.assumptions.isFrozenInt(v)) continue
            val d = state.rootDomains[v]
            var chosen: Long? = null
            var candidate = d.min
            while (true) {
                if (candidate in exceptValues || candidate !in used) {
                    chosen = candidate
                    break
                }
                if (candidate == d.max) break
                candidate = d.higher(candidate)
            }
            val value = chosen ?: return false
            state.assignment.setInt(v, value)
            if (value !in exceptValues) used.add(value)
        }
        return seededDistinct(state)
    }

    private fun seedByMatching(state: LocalSearchState): Boolean {
        val taken = LongHashSet()
        val freeVars = IntArrayList()
        for (i in vars.indices) {
            if (!presentInvFn(state, i)) continue
            val v = vars[i]
            if (!state.assumptions.isFrozenInt(v)) {
                freeVars.add(v)
                continue
            }
            val value = state.assignment.intValue(v)
            if (value !in exceptValues && !taken.add(value)) return false
        }
        val values = LongArrayList()
        val ids = MutableLongIntMap()
        val m = freeVars.size
        val valuesPerVar = Array(m) { k ->
            val allowed = IntArrayList()
            val domain = state.rootDomains[freeVars[k]]
            var candidate = domain.min
            while (true) {
                if (candidate !in exceptValues && candidate !in taken) {
                    var id = ids.getOrDefault(candidate, -1)
                    if (id < 0) {
                        id = values.size
                        values.add(candidate)
                        ids.put(candidate, id)
                    }
                    allowed.add(id)
                }
                // A domain retaining m candidates cannot violate Hall for any subset of m free positions.
                if (allowed.size == m || candidate == domain.max) break
                candidate = domain.higher(candidate)
            }
            allowed.toIntArray()
        }
        val matchVar = IntArray(m) { -1 }
        val matchVal = IntArray(values.size) { -1 }
        val scratch = ReginAugmentScratch(m, values.size)
        for (k in 0 until m) {
            reginTryAugment(k, valuesPerVar, matchVar, matchVal, scratch, scratch.nextStamp())
        }
        for (k in 0 until m) {
            val v = freeVars[k]
            val id = matchVar[k]
            val value = if (id >= 0) values[id] else {
                var fallback: Long? = null
                exceptValues.forEach { if (fallback == null && it in state.rootDomains[v]) fallback = it }
                fallback ?: return false
            }
            state.assignment.setInt(v, value)
        }
        return seededDistinct(state)
    }

    private fun seededDistinct(state: LocalSearchState): Boolean {
        val used = LongHashSet()
        for (i in vars.indices) {
            if (!presentInvFn(state, i)) continue
            val value = state.assignment.intValue(vars[i])
            if (value !in exceptValues && !used.add(value)) return false
        }
        return true
    }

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
        if (swapsAdded > 0) return
        val cur = state.assignment.intValue(occupant)
        if (cur < d.max) sink.addChannelingIntSet(state, occupant, d.higher(cur))
        if (cur > d.min) sink.addChannelingIntSet(state, occupant, d.lower(cur))
    }

    override fun proposeStructuredMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        proposeRandomSwaps(state, vars, sink, GLOBAL_STRUCTURED_MOVE_CAP, GLOBAL_MOVE_ATTEMPT_STRIDE) { s, idx ->
            presentInvFn(s, idx)
        }
    }

    internal fun proposeOwnedSwaps(state: LocalSearchState, factorId: Int, variable: Int, sink: MoveSink) {
        if (presents.isNotEmpty() || !exceptValues.isEmpty()) return
        if (state.seeding.ownerInt?.get(variable) != factorId || isViolated(state, factorId)) return
        val left = vars.indexOf(variable)
        if (left < 0) return
        val previous = sink.proposer
        val before = sink.size
        val start = state.rng.nextInt(vars.size)
        try {
            sink.proposer = factorId
            if (!allowsSwapCoordinate(state, left, sink)) return
            val attempts = minOf(vars.size, GLOBAL_STRUCTURED_MOVE_CAP * GLOBAL_MOVE_ATTEMPT_STRIDE)
            for (step in 0 until attempts) {
                proposeSwap(state, left, (start + step) % vars.size, sink)
                if (sink.size - before >= GLOBAL_STRUCTURED_MOVE_CAP) break
            }
        } finally {
            sink.proposer = previous
        }
    }

    internal fun allowsSwapCoordinate(state: LocalSearchState, index: Int, sink: MoveSink): Boolean =
        presentInvFn(state, index) && sink.allowsInt(vars[index]) &&
            state.rootDomains[vars[index]].min != state.rootDomains[vars[index]].max

    internal fun proposeSwap(state: LocalSearchState, ai: Int, bi: Int, sink: MoveSink) {
        val a = vars[ai]
        val b = vars[bi]
        if (a == b || !presentInvFn(state, ai) || !presentInvFn(state, bi)) return
        if (!sink.allowsInt(a) || !sink.allowsInt(b)) return
        val va = state.assignment.intValue(a)
        val vb = state.assignment.intValue(b)
        if (va == vb || vb !in state.rootDomains[a] || va !in state.rootDomains[b]) return
        sink.addCompound(listOf(Move.IntSet(a, vb), Move.IntSet(b, va)))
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
