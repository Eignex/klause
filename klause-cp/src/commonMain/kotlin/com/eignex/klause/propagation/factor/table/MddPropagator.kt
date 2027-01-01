package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Mdd
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.ExtensionalSupportProvider
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.propagation.factor.table.internals.MddExplainer
import com.eignex.klause.propagation.factor.table.internals.MddIncrementalState
import com.eignex.klause.propagation.factor.table.internals.MddTransitionIndex
import com.eignex.klause.propagation.longAt

internal class MddPropagator(
    private val mdd: Mdd,
    transitionIndex: MddTransitionIndex?,
) : InterruptiblePropagator, ExtensionalSupportProvider {
    private val intVars = mdd.intVars

    override fun supportCounts(
        state: PropagationState,
        factorId: Int,
        variable: Int,
        values: LongArray,
        visit: () -> Boolean,
    ): ExtensionalSupportCounts? =
        (state.refPayload[factorId] as? MddIncrementalState)?.supportCounts(variable, values, visit)

    override fun interrupted(state: PropagationState, factorId: Int) {
        (state.refPayload[factorId] as? MddIncrementalState)?.invalidate()
    }

    override val expensiveBake: Boolean get() = true

    override val initialIntEventWatches: IntArray = IntEvent.allEventWatches(intVars)

    override val consumesIntEventDelta: Boolean = true

    // Built once and shared with the incremental state, so a large diagram is not indexed twice.
    private val index by lazy(LazyThreadSafetyMode.NONE) { transitionIndex ?: MddTransitionIndex.build(mdd) }
    private val explainer = MddExplainer(mdd) { index }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = if (state.undoLogging) {
        explainer.conflict(state, state.undo.size)
    } else {
        collectHoleAndBoundAntecedents(state, intVars)
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        when (payload[0]) {
            MddIncrementalState.PRUNE -> {
                val value = if (payload.size < 4) null else longAt(payload, 2)
                explainer.prune(state, payload[1], atTrail, value)
            }
            MddIncrementalState.PRUNE_LOWER ->
                explainer.pruneBound(state, payload[1], lower = true, longAt(payload, 2), atTrail)
            MddIncrementalState.PRUNE_UPPER ->
                explainer.pruneBound(state, payload[1], lower = false, longAt(payload, 2), atTrail)
            else -> explainer.costBound(state, lower = payload[1] == 1, atTrail)
        }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val inc = (state.refPayload[factorId] as? MddIncrementalState) ?: run {
            val fresh = MddIncrementalState(state, mdd, index)
            state.refPayload[factorId] = fresh
            fresh
        }
        return inc.propagate(state, factorId)
    }
}
