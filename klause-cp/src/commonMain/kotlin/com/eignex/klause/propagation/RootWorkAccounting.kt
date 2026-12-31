package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.resources.RootWorkMeter
import com.eignex.klause.solver.resources.rootConstructionEntries
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
class RootWorkAccounting(
    private val outer: ExecutionControl,
    private val state: PropagationState,
) : ExecutionControl() {
    private val meter = outer.accounting as? RootWorkMeter
    private val fallback = if (meter == null) outer.accounting else null
    private var reported = 0L

    init {
        construction(state.problem.rootConstructionEntries())
        flush()
    }

    override fun isCancelled(): Boolean {
        flush()
        return outer()
    }

    override fun deadline() = outer.deadline()
    override val accounting get() = outer.accounting
    override val admission get() = admissionFrom(outer)
    override val workScheduled get() = outer.workScheduled
    override val stopPolling get() = outer.stopPolling

    fun construction(entries: Long) {
        if (entries <= 0L) return
        if (meter != null) meter.construction(entries) else fallback?.charge(entries)
    }

    fun flush() {
        val current = state.work
        val delta = current - reported
        if (delta > 0L) {
            if (meter != null) meter.propagation(delta) else fallback?.charge(delta)
            reported = current
        }
    }
}
