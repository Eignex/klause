package com.eignex.klause.factor.global

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.ReasonLiterals
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.klause.propagation.domainAt
import com.eignex.klause.propagation.lazyReason
import com.eignex.util.arrays.emptyIntArray
import com.eignex.util.collections.LongArrayList
import com.eignex.util.collections.MutableLongIntMap

internal class BinPackingPropagator(
    private val bins: IntArray,
    private val sizes: LongArray,
    private val capacity: Long,
) : InterruptiblePropagator {

    override val initialIntEventWatches: IntArray = IntEvent.fixedEventWatches(bins)

    override fun interrupted(state: PropagationState, factorId: Int) {
        state.propagatorFailures.remove(this)
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.propagatorFailures[this] ?: collectHoleAndBoundAntecedents(state, bins)

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        binReason(state, unpackBin(payload), atTrail)

    @Suppress("ReturnCount")
    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.propagatorFailures.remove(this)
        val scratch = (state.refPayload[factorId] as? Scratch) ?: Scratch().also { state.refPayload[factorId] = it }
        val binSlot = scratch.binSlot.also { it.clear() }
        val fixedBins = scratch.fixedBins.also { it.clear() }
        val fixedLoads = scratch.fixedLoads.also { it.clear() }
        var hasUnfixed = false
        for (i in bins.indices) {
            state.checkFiniteWork()
            val size = sizes[i]
            if (size == 0L) continue
            if (size > capacity) {
                state.propagatorFailures[this] = emptyIntArray()
                return false
            }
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
                    if (size > capacity - prev) {
                        state.propagatorFailures[this] = binReason(state, bin, state.undo.size)
                        return false
                    }
                    fixedLoads[slot] = prev + size
                }
            } else {
                hasUnfixed = true
            }
        }
        if (!hasUnfixed || fixedBins.isEmpty()) return true
        val slotReasons = if (state.currentLevel == 0) null else arrayOfNulls<IntArray>(fixedBins.size)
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
                    if (bin !in state.intDomains[v]) continue
                    val ant = reasonForBin(state, slotReasons, slot, bin)
                    if (!state.excludeIntValue(v, bin, ant)) {
                        state.propagatorFailures[this] = ReasonLiterals().apply {
                            addBinFixedItems(state, bin, state.undo.size)
                            collectHoleAndBoundAntecedents(state, intArrayOf(v))?.forEach { add(it) }
                        }.literals()
                        return false
                    }
                }
            }
        }
        return true
    }

    private fun reasonForBin(
        state: PropagationState,
        slotReasons: Array<IntArray?>?,
        slot: Int,
        bin: Long,
    ): IntArray? {
        if (slotReasons == null) return null
        slotReasons[slot]?.let { return it }
        val built = if (state.undoLogging) {
            state.lazyReason(intArrayOf((bin ushr 32).toInt(), bin.toInt()))
        } else {
            binReason(state, bin, state.undo.size)
        }
        slotReasons[slot] = built
        return built
    }

    private fun binReason(state: PropagationState, bin: Long, atTrail: Int): IntArray =
        ReasonLiterals().apply { addBinFixedItems(state, bin, atTrail) }.literals()

    private fun ReasonLiterals.addBinFixedItems(state: PropagationState, bin: Long, atTrail: Int) {
        val logging = state.undoLogging
        for (k in bins.indices) {
            if (sizes[k] == 0L) continue
            val v = bins[k]
            val d = if (logging) state.domainAt(v, atTrail) else state.intDomains[v]
            if (d.isFixed && d.min == bin) {
                val root = state.rootDomains[v]
                if (root.min != root.max) add(Lit.make(state.atomVarEq(v, bin), false))
            }
        }
    }

    private fun unpackBin(payload: IntArray): Long =
        (payload[0].toLong() shl 32) or (payload[1].toLong() and 0xFFFFFFFFL)

    private class Scratch {
        val binSlot = MutableLongIntMap()
        val fixedBins = LongArrayList()
        val fixedLoads = LongArrayList()
    }
}
