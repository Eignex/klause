package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi
import kotlin.time.ComparableTimeMark

// A token that fires when cancelled does and reads deadlineOf each time, so a re-armed deadline stays current. It
// carries no work meter. Adapters wrapping a predicate build it from this rather than a bare lambda, which
// ExecutionControl.shorten would read as having no time limit.
@InternalKlauseApi
fun cancelledWhen(
    deadlineOf: () -> ComparableTimeMark?,
    workScheduledOf: () -> Boolean = { false },
    pollingOf: () -> StopPolling? = { null },
    cancelled: () -> Boolean,
): ExecutionControl = PredicateExecutionControl(cancelled, deadlineOf, workScheduledOf, pollingOf)

internal class CountingControl(
    private val parent: ExecutionControl,
    private val record: (Long) -> Unit,
    private val includeAdmitted: Boolean,
) : ExecutionControl() {
    override fun isCancelled(): Boolean = parent()
    override fun deadline() = parent.deadline()
    override val workScheduled get() = !includeAdmitted && parent.workScheduled
    override val accounting = WorkMeter { units ->
        record(units)
        parent.charge(units)
    }
    override val admission: ArithmeticWorkSource? get() {
        if (!includeAdmitted) return null
        val source = parent.admission ?: return null
        return object : ArithmeticWorkSource by source {
            override fun reserve(maximum: Int) = reserveWork(maximum, emptyList(), source) { record(it.toLong()) }
        }
    }
}

// Stays stopped once the owner has answered a stop.
@InternalKlauseApi
fun ExecutionControl.latched(): ExecutionControl {
    if (this === ExecutionControl.Never) return this
    val owner = this
    return object : ExecutionControl(owner) {
        private var stopped = false
        override fun isCancelled(): Boolean {
            if (!stopped && owner()) stopped = true
            return stopped
        }
    }
}
