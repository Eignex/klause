package com.eignex.klause.factor.table

import com.eignex.klause.factor.arithmetic.internals.collectHoleAndBoundAntecedents
import com.eignex.klause.factor.table.internals.MddExplainer
import com.eignex.klause.factor.table.internals.MddIncrementalState
import com.eignex.klause.factor.table.internals.MddTransitionIndex
import com.eignex.klause.propagation.ExtensionalSupportCounts
import com.eignex.klause.propagation.ExtensionalSupportProvider
import com.eignex.klause.propagation.IntEvent
import com.eignex.klause.propagation.InterruptiblePropagator
import com.eignex.klause.propagation.PropagationState

@Suppress("LongParameterList")
internal class MddPropagator(
    val boolVars: IntArray,
    val intVars: IntArray,
    private val seq: IntArray,
    private val numStatesPerLayer: IntArray,
    private val layerStarts: IntArray,
    private val transitions: LongArray,
    private val initial: Int,
    private val accepting: IntArray,
    private val recordStride: Int,
    private val cost: Int,
    private val transitionIndex: MddTransitionIndex? = null,
    private val symbolHi: LongArray? = null,
) : InterruptiblePropagator, ExtensionalSupportProvider {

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
    private val index by lazy(LazyThreadSafetyMode.NONE) {
        transitionIndex ?: MddTransitionIndex.build(
            transitions, layerStarts, numStatesPerLayer, recordStride, symbolHi,
        )
    }

    private val explainer = MddExplainer(
        seq, numStatesPerLayer, transitions, recordStride, initial, accepting, cost, symbolHi,
    ) { index }

    override fun conflictReason(state: PropagationState, factorId: Int): IntArray? = if (state.undoLogging) {
        explainer.conflict(state, state.undo.size)
    } else {
        collectHoleAndBoundAntecedents(state, intVars)
    }

    override fun explain(state: PropagationState, factorId: Int, payload: IntArray, atTrail: Int, atLevel: Int) =
        when (payload[0]) {
            MddIncrementalState.PRUNE -> {
                val value = if (payload.size < 4) null else unpackLong(payload[2], payload[3])
                explainer.prune(state, payload[1], atTrail, value)
            }
            MddIncrementalState.PRUNE_LOWER ->
                explainer.pruneBound(state, payload[1], lower = true, unpackLong(payload[2], payload[3]), atTrail)
            MddIncrementalState.PRUNE_UPPER ->
                explainer.pruneBound(state, payload[1], lower = false, unpackLong(payload[2], payload[3]), atTrail)
            else -> explainer.costBound(state, lower = payload[1] == 1, atTrail)
        }

    override fun propagate(state: PropagationState, factorId: Int): Boolean {
        state.finiteWork.begin()
        val inc = (state.refPayload[factorId] as? MddIncrementalState) ?: run {
            val fresh = MddIncrementalState(
                state, seq, numStatesPerLayer, layerStarts, transitions, initial, accepting, recordStride, cost,
                index, symbolHi,
            )
            state.refPayload[factorId] = fresh
            fresh
        }
        return inc.propagate(state, factorId)
    }

    private fun unpackLong(hi: Int, lo: Int): Long = (hi.toLong() shl 32) or (lo.toLong() and 0xFFFFFFFFL)
}
