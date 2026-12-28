package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.bounding.LpPremisedBound
import com.eignex.klause.lp.bounding.LpPropagator
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.solver.search.SearchContext
import com.eignex.util.collections.IntArrayList

// Tracks published integer bound sides that may need assertion into the scoped LP,
// including sides restored or lost when LP scopes retract.
internal class PublishedIntBounds(private val numIntVars: Int) {
    private val numSlots = numIntVars * 2
    private val pending = PendingIndices(numSlots, all = numIntVars > 0)
    private val scopedSlots = IntArrayList()
    private val scopedDepths = IntArrayList()
    private val scopedPrevDepths = IntArrayList()
    private val lastScopedDepth = IntArray(numSlots)
    private val pendingScopedBuffer = IntArrayList()

    fun mark(variable: Int, upper: Boolean) {
        if (variable in 0 until numIntVars) {
            pending.mark((variable shl 1) or (if (upper) 1 else 0))
        }
    }

    fun markBoth(variable: Int) {
        if (variable in 0 until numIntVars) {
            val base = variable shl 1
            pending.mark(base)
            pending.mark(base or 1)
        }
    }

    fun retract(decisionLevel: Int) {
        while (!scopedDepths.isEmpty() && scopedDepths.last() > decisionLevel) {
            val last = scopedDepths.size - 1
            val slot = scopedSlots[last]
            lastScopedDepth[slot] = scopedPrevDepths[last]
            scopedSlots.truncateTo(last)
            scopedDepths.truncateTo(last)
            scopedPrevDepths.truncateTo(last)
            pending.mark(slot)
        }
    }

    fun assertPending(
        context: SearchContext,
        numRealVars: Int,
        lp: LpPropagator,
        stop: LinearOperationCancellation,
    ): LpBoundBatchResult {
        val state = lp.state ?: return LpBoundBatchResult.Declined(0)
        state.conflict?.let { return LpBoundBatchResult.Conflict(0, it) }
        val depth = state.depth
        retract(depth)
        if (numIntVars == 0 || (!pending.all && pending.size == 0)) return LpBoundBatchResult.Applied(0)
        return applyPending(context, numRealVars, lp, state, depth, stop)
    }

    private fun applyPending(
        context: SearchContext,
        numRealVars: Int,
        lp: LpPropagator,
        state: LpExactState,
        depth: Int,
        stop: LinearOperationCancellation,
    ): LpBoundBatchResult {
        val full = pending.all
        val count = if (full) numSlots else pending.size
        var single: LpPremisedBound? = null
        var batch: ArrayList<LpPremisedBound>? = null
        pendingScopedBuffer.clear()
        for (position in 0 until count) {
            if (stop.poll()) return LpBoundBatchResult.Declined(0)
            val slot = if (full) position else pending[position]
            val bound = collectBound(slot, context, numRealVars, state, depth) ?: continue
            if (single == null && batch == null) {
                single = bound
            } else {
                val list = batch ?: ArrayList<LpPremisedBound>(4).also {
                    it.add(checkNotNull(single))
                    single = null
                    batch = it
                }
                list.add(bound)
            }
        }
        val result = when {
            batch != null -> lp.assertBounds(batch)
            single != null -> lp.assertBounds(single)
            else -> LpBoundBatchResult.Applied(0)
        }
        if (result is LpBoundBatchResult.Applied) {
            commitScoped(depth)
            pending.clear()
        }
        return result
    }

    private fun collectBound(
        slot: Int,
        context: SearchContext,
        numRealVars: Int,
        state: LpExactState,
        depth: Int,
    ): LpPremisedBound? {
        val integer = slot ushr 1
        val upper = (slot and 1) != 0
        val value = (if (upper) context.intUpperBound(integer) else context.intLowerBound(integer)) ?: return null
        val column = numRealVars + integer
        val active = state.activeSide(column, upper)
        val side = strongerIntegerSide(value, upper, active?.side)
        if (side == null) {
            if (depth > 0 && active != null && active.depth > 0 && lastScopedDepth[slot] < active.depth) {
                pendingScopedBuffer.add(slot)
            }
            return null
        }
        if (depth > 0) pendingScopedBuffer.add(slot)
        val premise = if (upper) context.intUpperBoundPremise(integer) else context.intLowerBoundPremise(integer)
        return LpPremisedBound(column, upper, side, premise)
    }

    private fun commitScoped(depth: Int) {
        if (depth <= 0) return
        for (index in 0 until pendingScopedBuffer.size) {
            val slot = pendingScopedBuffer[index]
            val prev = lastScopedDepth[slot]
            if (prev >= depth) continue
            scopedSlots.add(slot)
            scopedDepths.add(depth)
            scopedPrevDepths.add(prev)
            lastScopedDepth[slot] = depth
        }
    }
}

private fun strongerIntegerSide(value: Long, upper: Boolean, active: ExactLpSide?): ExactLpSide? {
    if (active == null) return ExactLpSide(ExactLpNumber.of(value))
    val activeLong = active.number.exactLong()
    if (activeLong != null) {
        val stronger = if (upper) value < activeLong else value > activeLong
        return if (stronger) ExactLpSide(ExactLpNumber.of(value)) else null
    }
    val activeValue = active.number.value
    if (activeValue.isInteger) {
        val stronger = if (upper) activeValue.signum() > 0 else activeValue.signum() < 0
        return if (stronger) ExactLpSide(ExactLpNumber.of(value)) else null
    }
    val candidate = ExactLpSide(ExactLpNumber.of(value))
    return if (candidate.strongerThan(active, upper)) candidate else null
}
