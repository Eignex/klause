package com.eignex.klause.propagation.factor.scheduling

import com.eignex.klause.factor.scheduling.BoxPacking
import com.eignex.klause.factor.scheduling.beforeDiffnEnd
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.saturatedSub
import com.eignex.util.numbers.times

internal class BoxPackingPropagator(private val boxes: BoxPacking) : Propagator {
    private val dimensions = boxes.dimensions
    private val origins = boxes.origins
    private val lengths = boxes.lengths

    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(boxes.intVars)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        if (boxes.n < 2) return true
        if (!volumeFits(state)) return false
        for (i in 0 until boxes.n) {
            for (j in i + 1 until boxes.n) {
                if (!separate(state, i * dimensions, j * dimensions)) return false
            }
        }
        return true
    }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? =
        state.failureReason ?: state.composeIntVarAtomAntecedents(boxes.intVars)

    // Each positive minimum-size core fits inside its box. Even the enclosing space of these
    // cores can have a span wider than Long, before the spans are multiplied together.
    private fun volumeFits(state: PropagationState): Boolean {
        val domains = state.intDomains
        val lower = LongArray(dimensions) { Long.MAX_VALUE }
        val upper = Array(dimensions) { bigIntOf(Long.MIN_VALUE) }
        var occupied = BIG_ZERO
        for (row in origins.indices step dimensions) {
            var volume = BIG_ONE
            for (axis in 0 until dimensions) {
                state.checkFiniteWork()
                val side = domains[lengths[row + axis]].min
                if (side <= 0L) {
                    volume = BIG_ZERO
                    break
                }
                volume *= bigIntOf(side)
            }
            if (volume == BIG_ZERO) continue
            occupied += volume
            for (axis in 0 until dimensions) {
                state.checkFiniteWork()
                val start = domains[origins[row + axis]]
                lower[axis] = minOf(lower[axis], start.min)
                val end = bigIntOf(start.max) + bigIntOf(domains[lengths[row + axis]].min)
                if (end > upper[axis]) upper[axis] = end
            }
        }
        if (occupied == BIG_ZERO) return true
        var capacity = BIG_ONE
        for (axis in 0 until dimensions) {
            state.checkFiniteWork()
            capacity *= upper[axis] - bigIntOf(lower[axis])
            if (capacity >= occupied) return true
        }
        return false
    }

    // One surviving alternative forces that ordering or a zero length. A second one
    // leaves a choice and the remaining axes need not be inspected.
    @Suppress("ReturnCount") // Stop scanning as soon as the pair has a proof or a choice.
    private fun separate(state: PropagationState, first: Int, second: Int): Boolean {
        val domains = state.intDomains
        var start = -1
        var limit = -1
        for (axis in 0 until dimensions) {
            state.checkFiniteWork()
            for (direction in 0..1) {
                val a = (if (direction == 0) first else second) + axis
                val b = (if (direction == 0) second else first) + axis
                val size = domains[lengths[a]]
                if (boxes.nonStrict && size.min <= 0L && size.max >= 0L) {
                    if (start >= 0 || size.min == size.max) return true
                    start = a
                }
                val x = domains[origins[a]]
                val y = domains[origins[b]]
                if (origins[a] == origins[b]) {
                    if (size.max <= 0L) return true
                    if (size.min > 0L) continue
                } else {
                    if (!beforeDiffnEnd(y.min, x.max, size.max)) return true
                    if (beforeDiffnEnd(y.max, x.min, size.min)) continue
                }
                if (start >= 0) return true
                start = a
                limit = b
            }
        }
        if (start < 0) return false
        val reason = state.composeIntVarAtomAntecedents(pairVariables(first, second))
        val side = lengths[start]
        if (limit < 0) {
            return state.tightenIntMin(side, 0L, reason) && state.tightenIntMax(side, 0L, reason)
        }
        val a = origins[start]
        val b = origins[limit]
        if (a == b) return state.tightenIntMax(side, 0L, reason)
        val x = domains[a].min
        val width = domains[side].min
        val end = domains[b].max
        return state.tightenIntMax(a, saturatedSub(end, width), reason) &&
            state.tightenIntMax(side, saturatedSub(end, x), reason) &&
            state.tightenIntMin(b, saturatedAdd(x, width), reason)
    }

    private fun pairVariables(first: Int, second: Int): IntArray {
        val vars = IntArray(4 * dimensions)
        for (axis in 0 until dimensions) {
            vars[4 * axis] = origins[first + axis]
            vars[4 * axis + 1] = lengths[first + axis]
            vars[4 * axis + 2] = origins[second + axis]
            vars[4 * axis + 3] = lengths[second + axis]
        }
        return vars
    }
}
