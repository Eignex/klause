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

    // A linear operation binds its meter before propagation and releases it after this guard expires.
    private val accountingSource = owner.takeUnless {
        it is LinearOperationCancellation && it.active && it.accounting == null
    }
    private var interrupted = false
    private var remaining = DIFFERENCE_GUARD_POLL_INTERVAL

    override val accounting get() = accountingSource?.accounting
    override val admission get() = admissionFrom(owner)
    override fun deadline() = owner.deadline()

    override fun isCancelled(): Boolean {
        if (nativeStop()) return true
        if (remaining <= 1) return forcePoll()
        remaining--
        return false
    }

    override fun unmeteredSteps(): Int =
        if (accountingSource != null || checkNativeAllowance || interrupted) 0 else remaining - 1

    override fun consumeUnmeteredSteps(steps: Int) {
        remaining -= steps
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
