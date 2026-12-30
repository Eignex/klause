package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Element
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator

internal class RealElementPropagator(private val factor: Element) : Propagator {
    override fun propagate(state: PropagationState, factorId: Int): Boolean =
        state.tightenIntMin(factor.idx, factor.indexOffset.toLong()) &&
            state.tightenIntMax(factor.idx, factor.indexOffset.toLong() + factor.size - 1)
}
