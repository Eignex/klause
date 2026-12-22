package com.eignex.klause.factor.global

import com.eignex.klause.factor.compressViolation
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.klause.localsearch.forEachCandidate
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact

private class BinPackingState(
    val slots: MutableLongIntMap = MutableLongIntMap(),
    val loads: LongArrayList = LongArrayList(),
    var overage: Long = 0L,
) {
    fun loadOf(bin: Long): Long {
        val slot = slots.getOrDefault(bin, -1)
        return if (slot < 0) 0L else loads[slot]
    }

    fun setLoad(bin: Long, load: Long) {
        val slot = slots.getOrDefault(bin, -1)
        if (slot < 0) {
            if (load != 0L) {
                slots.put(bin, loads.size)
                loads.add(load)
            }
        } else {
            loads[slot] = load
        }
    }
}

internal class BinPackingInvariant(
    private val bins: IntArray,
    private val sizes: LongArray,
    private val capacity: Long,
) : Invariant {

    private val fitsLong: Boolean
    private val uniqueVars: IntArray
    private val varSizes: MutableIntLongMap

    init {
        var total = 0L
        var fits = true
        for (s in sizes) {
            if (s > Long.MAX_VALUE - total) {
                fits = false
                break
            }
            total += s
        }
        fitsLong = fits
        if (fits) {
            val aggregated = MutableIntLongMap()
            for (i in bins.indices) {
                val s = sizes[i]
                if (s > 0L) aggregated.put(bins[i], aggregated.getOrDefault(bins[i], 0L) + s)
            }
            varSizes = aggregated
            val vars = IntArray(aggregated.size)
            var idx = 0
            aggregated.forEach { v, _ -> vars[idx++] = v }
            uniqueVars = vars
        } else {
            varSizes = MutableIntLongMap()
            uniqueVars = bins.distinct().toIntArray()
        }
    }

    override fun initialize(state: LocalSearchState, factorId: Int) {
        if (fitsLong) {
            val s = BinPackingState()
            var overage = 0L
            for (v in uniqueVars) {
                val size = varSizes.getOrDefault(v, 0L)
                if (size == 0L) continue
                val bin = state.assignment.intValue(v)
                val prev = s.loadOf(bin)
                val next = prev + size
                s.setLoad(bin, next)
                overage += excess(next) - excess(prev)
            }
            s.overage = overage
            state.refPayload[factorId] = s
        } else {
            state.longPayload[factorId] = computeWideOverage(state)
        }
    }

    override fun isViolated(state: LocalSearchState, factorId: Int): Boolean =
        currentOverage(state, factorId) > 0L

    override fun violationDegree(state: LocalSearchState, factorId: Int): Int =
        compressViolation(currentOverage(state, factorId), state.violationSoftCap)

    override fun deltaIfIntSet(state: LocalSearchState, factorId: Int, intVar: Int, newValue: Long): Int {
        val oldValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        if (fitsLong) {
            val size = varSizes.getOrDefault(intVar, 0L)
            if (size == 0L) return 0
            val s = state.refPayload[factorId] as BinPackingState
            val oldLoad = s.loadOf(oldValue)
            val newLoad = s.loadOf(newValue)
            val after = s.overage +
                (excess(oldLoad - size) - excess(oldLoad)) +
                (excess(newLoad + size) - excess(newLoad))
            return compressViolation(after, state.violationSoftCap) -
                compressViolation(s.overage, state.violationSoftCap)
        }
        val before = state.longPayload[factorId]
        val after = computeWideOverage(state, overrideVar = intVar, overrideValue = newValue, interruptible = true)
        return compressViolation(after, state.violationSoftCap) - compressViolation(before, state.violationSoftCap)
    }

    override fun applyIntSet(state: LocalSearchState, factorId: Int, intVar: Int, oldValue: Long): Int {
        val newValue = state.assignment.intValue(intVar)
        if (oldValue == newValue) return 0
        if (fitsLong) {
            val size = varSizes.getOrDefault(intVar, 0L)
            if (size == 0L) return 0
            val s = state.refPayload[factorId] as BinPackingState
            val before = s.overage
            val oldLoad = s.loadOf(oldValue)
            val reduced = oldLoad - size
            s.setLoad(oldValue, reduced)
            val newLoad = s.loadOf(newValue)
            val raised = newLoad + size
            s.setLoad(newValue, raised)
            s.overage = before +
                (excess(reduced) - excess(oldLoad)) +
                (excess(raised) - excess(newLoad))
            return compressViolation(s.overage, state.violationSoftCap) -
                compressViolation(before, state.violationSoftCap)
        }
        val before = state.longPayload[factorId]
        val after = computeWideOverage(state)
        state.longPayload[factorId] = after
        return compressViolation(after, state.violationSoftCap) - compressViolation(before, state.violationSoftCap)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val bp = if (fitsLong) state.refPayload[factorId] as BinPackingState else null
        for (v in uniqueVars) {
            state.checkScoringWork()
            val cur = state.assignment.intValue(v)
            if (bp != null && bp.loadOf(cur) <= capacity) continue
            var pick: Long? = null
            state.rootDomains[v].forEachCandidate(state.rng) { candidate ->
                if (pick == null && candidate != cur) pick = candidate
            }
            pick?.let { sink.addChannelingIntSet(state, v, it) }
        }
    }

    private fun excess(load: Long): Long = if (load > capacity) load - capacity else 0L

    private fun currentOverage(state: LocalSearchState, factorId: Int): Long =
        if (fitsLong) (state.refPayload[factorId] as BinPackingState).overage else state.longPayload[factorId]

    private fun computeWideOverage(
        state: LocalSearchState,
        overrideVar: Int = -1,
        overrideValue: Long = 0L,
        interruptible: Boolean = false,
    ): Long {
        val loads = HashMap<Long, BigInt>()
        for (i in bins.indices) {
            if (interruptible) state.checkScoringWork()
            val s = sizes[i]
            if (s == 0L) continue
            val v = bins[i]
            val bin = if (v == overrideVar) overrideValue else state.assignment.intValue(v)
            val prev = loads[bin]
            loads[bin] = if (prev == null) bigIntOf(s) else prev + bigIntOf(s)
        }
        val capBig = bigIntOf(capacity)
        val maxBig = bigIntOf(Long.MAX_VALUE)
        var overage = bigIntOf(0L)
        for (load in loads.values) {
            if (interruptible) state.checkScoringWork()
            if (load > capBig) {
                overage += load - capBig
                if (overage >= maxBig) return Long.MAX_VALUE
            }
        }
        return overage.toLongExact()
    }
}
