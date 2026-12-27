package com.eignex.klause.factor.global

import com.eignex.klause.config.DEFAULT_DOMAIN_WALK_CAP
import com.eignex.klause.factor.compressViolation
import com.eignex.klause.factor.violationChange
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.forEachValue
import com.eignex.klause.ir.randomValue
import com.eignex.klause.localsearch.Invariant
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.MoveSink
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableIntLongMap
import com.eignex.util.collections.MutableLongIntMap
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.toLongExact
import kotlin.random.Random

private class BinRepairTracker(private val capacity: Long) {
    private var size: Long = 0L
    private var bestFit: Long = 0L
    private var bestFitLoad: Long = 0L
    private var bestFitTies: Int = 0
    private var randomFit: Long = 0L
    private var fitSeen: Int = 0
    private var bestPartial: Long = 0L
    private var minPartialLoad: Long = Long.MAX_VALUE
    private var partialTies: Int = 0
    private var fallback: Long = 0L
    private var fallbackSeen: Int = 0

    fun reset(itemSize: Long) {
        size = itemSize
        bestFit = 0L
        bestFitLoad = 0L
        bestFitTies = 0
        randomFit = 0L
        fitSeen = 0
        bestPartial = 0L
        minPartialLoad = Long.MAX_VALUE
        partialTies = 0
        fallback = 0L
        fallbackSeen = 0
    }

    fun observe(candidate: Long, load: Long, rng: Random) {
        when {
            load + size <= capacity -> observeFit(candidate, load, rng)
            fitSeen == 0 && load < capacity -> observePartial(candidate, load, rng)
            fitSeen == 0 && partialTies == 0 && rng.nextInt(++fallbackSeen) == 0 -> fallback = candidate
        }
    }

    private fun observeFit(candidate: Long, load: Long, rng: Random) {
        if (rng.nextInt(++fitSeen) == 0) randomFit = candidate
        if (load > bestFitLoad) {
            bestFitLoad = load
            bestFit = candidate
            bestFitTies = 1
        } else if (load > 0L && load == bestFitLoad && rng.nextInt(++bestFitTies) == 0) {
            bestFit = candidate
        }
    }

    private fun observePartial(candidate: Long, load: Long, rng: Random) {
        if (load < minPartialLoad) {
            minPartialLoad = load
            bestPartial = candidate
            partialTies = 1
        } else if (load == minPartialLoad && rng.nextInt(++partialTies) == 0) {
            bestPartial = candidate
        }
    }

    fun emit(state: LocalSearchState, variable: Int, sink: MoveSink) {
        when {
            fitSeen > 0 -> {
                if (bestFitTies > 0) sink.addChannelingIntSet(state, variable, bestFit)
                if (bestFitTies == 0 || randomFit != bestFit) sink.addChannelingIntSet(state, variable, randomFit)
            }
            partialTies > 0 -> sink.addChannelingIntSet(state, variable, bestPartial)
            fallbackSeen > 0 -> sink.addChannelingIntSet(state, variable, fallback)
        }
    }
}

private class BinPackingState(
    val slots: MutableLongIntMap = MutableLongIntMap(),
    val slotBins: LongArrayList = LongArrayList(),
    val loads: LongArrayList = LongArrayList(),
    var overage: Long = 0L,
) {
    fun loadOf(bin: Long): Long {
        val slot = slots.getOrDefault(bin, -1)
        return if (slot < 0) 0L else loads[slot]
    }

    fun setLoad(bin: Long, load: Long) {
        if (load == 0L) {
            val slot = slots.removeAndGet(bin, -1)
            if (slot < 0) return
            val last = loads.size - 1
            if (slot != last) {
                val movedBin = slotBins[last]
                slotBins[slot] = movedBin
                loads[slot] = loads[last]
                slots.put(movedBin, slot)
            }
            slotBins.truncateTo(last)
            loads.truncateTo(last)
            return
        }
        val slot = slots.getOrDefault(bin, -1)
        if (slot < 0) {
            slots.put(bin, loads.size)
            slotBins.add(bin)
            loads.add(load)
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
            return state.violationChange(before = s.overage, after = after)
        }
        val before = state.longPayload[factorId]
        val after = computeWideOverage(state, overrideVar = intVar, overrideValue = newValue, interruptible = true)
        return state.violationChange(before = before, after = after)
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
            return state.violationChange(before = before, after = s.overage)
        }
        val before = state.longPayload[factorId]
        val after = computeWideOverage(state)
        state.longPayload[factorId] = after
        return state.violationChange(before = before, after = after)
    }

    override fun proposeRepairMoves(state: LocalSearchState, factorId: Int, sink: MoveSink) {
        if (!isViolated(state, factorId)) return
        val bp = if (fitsLong) state.refPayload[factorId] as BinPackingState else null
        val tracker = if (bp != null) BinRepairTracker(capacity) else null
        for (v in uniqueVars) {
            state.checkScoringWork()
            val cur = state.assignment.intValue(v)
            if (bp == null || tracker == null) {
                proposeRandomOtherBin(state, v, cur, sink)
            } else if (bp.loadOf(cur) > capacity) {
                tracker.reset(varSizes.getOrDefault(v, 0L))
                state.rootDomains[v].forEachRepairBin(state) { candidate ->
                    if (candidate != cur) tracker.observe(candidate, bp.loadOf(candidate), state.rng)
                }
                tracker.emit(state, v, sink)
            }
        }
    }

    private fun proposeRandomOtherBin(state: LocalSearchState, variable: Int, cur: Long, sink: MoveSink) {
        var pick = 0L
        var seen = 0
        state.rootDomains[variable].forEachRepairBin(state) { candidate ->
            if (candidate != cur && state.rng.nextInt(++seen) == 0) pick = candidate
        }
        if (seen > 0) sink.addChannelingIntSet(state, variable, pick)
    }

    private inline fun IntDomain.forEachRepairBin(state: LocalSearchState, action: (Long) -> Unit) {
        val span = spanOrNull(DEFAULT_DOMAIN_WALK_CAP)
        if (span != null) {
            span.forEachValue(action)
        } else {
            action(min)
            action(max)
            repeat(state.tuning.wideDomainDraws) { action(randomValue(state.rng)) }
        }
    }

    private fun excess(load: Long): Long = if (load > capacity) load - capacity else 0L

    private fun currentOverage(state: LocalSearchState, factorId: Int): Long =
        if (fitsLong) (state.refPayload[factorId] as BinPackingState).overage else state.longPayload[factorId]

    internal fun retainedBinSlots(state: LocalSearchState, factorId: Int): Int {
        if (!fitsLong) return 0
        val s = state.refPayload[factorId] as BinPackingState
        return maxOf(s.slots.size, s.loads.size)
    }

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
