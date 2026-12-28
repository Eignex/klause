package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.table.internals.RegularExplainer
import com.eignex.klause.factor.table.internals.RegularIncrementalState
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.checkFiniteWork
import com.eignex.util.arrays.emptyIntArray

internal class RegularPropagator(
    private val seq: IntArray,
    private val numStates: Int,
    private val alphabetSize: Int,
    private val transitions: LongArray,
    private val q0: Int,
    private val accepting: IntArray,
) : InterruptiblePropagator {

    override val expensiveBake: Boolean get() = true

    override fun interrupted(state: PropagationState, factorId: Int) {
        (state.refPayload[factorId] as? RegularIncrementalState)?.invalidate()
    }

    // GAC over interior domains needs every event kind; the incremental state recomputes only the layers a
    // changed position reaches.
    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(seq)

    override val consumesIntEventDelta: Boolean = true

    private val explainer = RegularExplainer(seq, numStates, alphabetSize, transitions, q0, accepting)

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? {
        if (state.undoLogging) return explainer.conflict(state, state.undo.size)
        val prefix = (state.refPayload[factorId] as? RegularIncrementalState)?.conflictPrefix ?: seq
        return collectHoleAndBoundAntecedents(state, prefix)
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        explainer.prune(state, payload[0], atTrail)

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        for (variable in seq) {
            state.checkFiniteWork()
            if (!state.tightenIntMin(variable, 1L, emptyIntArray()) ||
                !state.tightenIntMax(variable, alphabetSize.toLong(), emptyIntArray())
            ) return false
        }
        val inc = (state.refPayload[factorId] as? RegularIncrementalState) ?: run {
            val fresh = RegularIncrementalState(state, seq, numStates, alphabetSize, transitions, q0, accepting)
            state.refPayload[factorId] = fresh
            fresh
        }
        return inc.propagate(state, factorId)
    }
}
