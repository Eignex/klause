package com.eignex.klause.factor.global

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

internal class BinPackingPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val bins: IntArray,
    private val sizes: LongArray,
    private val capacity: Long,
) : InterruptiblePropagator {

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(bins)

    override fun interrupted(state: PropagationState, factorId: Int) = Unit

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        collectHoleAndBoundAntecedents(state, bins)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val binSlot = MutableLongIntMap()
        val fixedBins = LongArrayList()
        val fixedLoads = LongArrayList()
        var hasUnfixed = false
        for (i in bins.indices) {
            state.checkFiniteWork()
            val size = sizes[i]
            if (size == 0L) continue
            if (size > capacity) return false
            val dom = state.intDomains[bins[i]]
            if (dom.isFixed) {
                val bin = dom.min
                val slot = binSlot.getOrDefault(bin, -1)
                if (slot < 0) {
                    binSlot.put(bin, fixedBins.size)
                    fixedBins.add(bin)
                    fixedLoads.add(size)
                } else {
                    val prev = fixedLoads[slot]
                    if (size > capacity - prev) return false
                    fixedLoads[slot] = prev + size
                }
            } else {
                hasUnfixed = true
            }
        }
        if (!hasUnfixed || fixedBins.isEmpty()) return true
        val ant = lazyAntecedents(state)
        for (i in bins.indices) {
            state.checkFiniteWork()
            val size = sizes[i]
            if (size == 0L) continue
            val v = bins[i]
            val dom = state.intDomains[v]
            if (dom.isFixed) continue
            for (slot in 0 until fixedBins.size) {
                state.checkFiniteWork()
                val load = fixedLoads[slot]
                if (size > capacity - load) {
                    val bin = fixedBins[slot]
                    if (bin in dom && !state.excludeIntValue(v, bin, ant)) return false
                }
            }
        }
        return true
    }

    private fun lazyAntecedents(state: PropagationState): IntArray? {
        val fixed = IntArray(bins.size)
        var count = 0
        for (v in bins) {
            if (state.intDomains[v].isFixed) fixed[count++] = v
        }
        return if (count == 0) null else collectHoleAndBoundAntecedents(state, fixed.copyOf(count))
    }
}
