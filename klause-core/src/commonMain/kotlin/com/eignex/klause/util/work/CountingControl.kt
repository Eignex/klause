package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter

// Count direct charges alone, or include settlements from admitted arithmetic work.
@InternalKlauseApi
fun ExecutionControl.counting(record: (Long) -> Unit): ExecutionControl =
    CountingControl(this, record, includeAdmitted = false)

@InternalKlauseApi
fun ExecutionControl.countingAdmitted(record: (Long) -> Unit): ExecutionControl =
    CountingControl(this, record, includeAdmitted = true)

private class CountingControl(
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
