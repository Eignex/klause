package com.eignex.klause.propagation.factor.global

import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factor.arithmetic.internals.collectLinearTightenAntecedents
import com.eignex.klause.propagation.factor.global.internals.LexOrderFilter
import com.eignex.klause.propagation.factor.global.internals.TypedBounds

internal class LexLessPropagator(
    val intVars: IntArray,
    private val xs: IntArray,
    private val ys: IntArray,
    strict: Boolean,
) : Propagator {

    // The length decides between sequences whose common positions are all equal.
    private val filter = LexOrderFilter(
        xs,
        ys,
        length = minOf(xs.size, ys.size),
        equalityAllowed = xs.size < ys.size || (xs.size == ys.size && !strict),
        TypedBounds(),
    )

    // Propagation reads only bounds, so interior value removals need no wake.
    override val initialIntEventWatches: IntArray = IntEvent.boundEventWatches(intVars)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        state.failureReason?.let { return state.composeIntVarAtomAntecedents(it) }
        val combined = IntArray(xs.size + ys.size).also {
            xs.copyInto(it, 0)
            ys.copyInto(it, xs.size)
        }
        return collectLinearTightenAntecedents(state, combined, excludeIdx = -1, extraLit = 0)
    }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        val refuted = filter.propagate(state) ?: return true
        state.failureReason = refuted
        return false
    }
}
