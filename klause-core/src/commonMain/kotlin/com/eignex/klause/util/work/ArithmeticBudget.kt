package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.WorkReservation
import com.eignex.kumulant.core.Concurrency

@InternalKlauseApi
open class ArithmeticBudget(
    private val parent: ExecutionControl,
    private val limit: Long?,
    concurrency: Concurrency = Concurrency.None,
) : ExecutionControl() {
    var execution: ArithmeticExecution? = null
    private val pool = WorkCreditPool(limit, concurrency)
    private val pools = listOf(pool)
    val spent: Long get() = pool.spent.let { it + minOf(execution?.admittedWork ?: 0L, Long.MAX_VALUE - it) }
    val limitReached: Boolean get() = limit?.let { spent >= it } == true
    protected open val reservationLimit: Long get() = Long.MAX_VALUE
    protected open val exhausted: Boolean get() = limitReached

    override fun isCancelled(): Boolean = limitReached || parent()
    override fun deadline() = if (parent.workScheduled) null else parent.deadline()
    override val workScheduled: Boolean get() = parent.workScheduled
    override val stopPolling get() = parent.stopPolling
    override val accounting: WorkMeter = WorkMeter { units ->
        pool.debit(units)
        parent.charge(units)
    }
    override val admission: ArithmeticWorkSource get() = object : PooledWorkSource(parent, pools) {
        override val drained get() = this@ArithmeticBudget.exhausted
        override fun reserve(maximum: Int): WorkReservation? {
            execution?.flush()
            val capacity = minOf(maximum.toLong(), reservationLimit).toInt()
            return if (capacity == 0) null else super.reserve(capacity)
        }
    }
}
