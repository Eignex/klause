package com.eignex.klause.theory.smt

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.StopPolling
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.unboundStopControl

internal class SmtQueryControl(private val cancellation: ExecutionControl) : ExecutionControl() {
    var queryStop: ExecutionControl = ExecutionControl.Never
        private set
    var hasOpenQuery: Boolean = false
        private set
    private var hasQueryStop: Boolean = false
    private var hasDistinctQueryStop: Boolean = false
    private var hasQueryAccounting: Boolean = false
    private val hasParentAccounting: Boolean = cancellation.accounting != null
    private var queryWorkLimit: Long = 0L
    var queryWorkUsed: Long = 0L
        private set

    private val workMeter = WorkMeter { units ->
        if (hasParentAccounting) cancellation.charge(units)
        if (hasQueryAccounting) queryStop.charge(units)
        if (queryWorkLimit > 0L) queryWorkUsed += units
    }

    override val accounting: WorkMeter?
        get() = if (hasParentAccounting || hasQueryAccounting || queryWorkLimit > 0L) workMeter else null

    override val workScheduled: Boolean
        get() = cancellation.workScheduled || (hasQueryStop && queryStop.workScheduled)

    override val stopPolling: StopPolling?
        get() {
            if (queryWorkLimit > 0L) return null
            if (hasQueryStop) {
                val queryPolling = queryStop.stopPolling ?: return null
                return if (cancellation === Never || cancellation.stopPolling != null) queryPolling else null
            }
            return cancellation.stopPolling
        }

    override fun isCancelled(): Boolean =
        (queryWorkLimit > 0L && queryWorkUsed >= queryWorkLimit) ||
            cancellation() ||
            (hasDistinctQueryStop && queryStop())

    fun begin(controls: SmtIncrementalQueryControls, probe: SmtProbeLimits, cut: ExecutionControl) {
        check(!hasOpenQuery) { "another SMT check is open" }
        hasOpenQuery = true
        queryStop = controls.cancellation or cut
        hasQueryStop = queryStop !== ExecutionControl.Never
        hasDistinctQueryStop = hasQueryStop &&
            queryStop.unboundStopControl() !== cancellation.unboundStopControl()
        hasQueryAccounting = queryStop.accounting != null
        queryWorkLimit = when {
            controls.workLimit > 0L && probe.workLimit > 0L -> minOf(controls.workLimit, probe.workLimit)
            controls.workLimit > 0L -> controls.workLimit
            else -> probe.workLimit
        }
        queryWorkUsed = 0L
    }

    fun finish() {
        hasOpenQuery = false
    }

    fun clear() {
        queryStop = ExecutionControl.Never
        hasQueryStop = false
        hasDistinctQueryStop = false
        hasQueryAccounting = false
        queryWorkLimit = 0L
        queryWorkUsed = 0L
    }
}
