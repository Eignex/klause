package com.eignex.klause.theory.qflra

import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.hasUnlimitedNativeAccounting
import com.eignex.klause.util.ExecutionControl

// Stop of one difference propagation call. The search's own limits are read at every checkpoint, external
// cancellation once per DIFFERENCE_GUARD_POLL_INTERVAL of them; a stop stays observed for the rest of the call.
internal class DifferenceGuardStop(
    private val context: SearchContext,
    private val owner: ExecutionControl,
) : ExecutionControl() {
    private val checkNativeAllowance = !context.hasUnlimitedNativeAccounting
    private var interrupted = false
    private var remaining = DIFFERENCE_GUARD_POLL_INTERVAL

    override val accounting get() = owner.accounting
    override val admission get() = admissionFrom(owner)
    override fun deadline() = owner.deadline()

    override fun isCancelled(): Boolean {
        if (nativeStop()) return true
        if (remaining <= 1) return forcePoll()
        remaining--
        return false
    }

    fun forcePoll(): Boolean {
        remaining = DIFFERENCE_GUARD_POLL_INTERVAL
        if (!nativeStop()) interrupted = context.cancelled() || owner.isCancelled()
        return nativeStop()
    }

    private fun nativeStop(): Boolean {
        if (!interrupted && checkNativeAllowance) interrupted = context.executionControls.exhausted
        return interrupted
    }
}
