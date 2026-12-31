package com.eignex.klause.solver.resources

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl

/**
 * A solve-wide decision and local-search allowance, retained across resumes, reseeds and repairs.
 *
 * Decision nodes cost one unit. Local-search instructions cost five quarters of a unit;
 * fractional charges carry across segments. Native engine statistics retain their own units.
 * Zero is an exhausted allowance; a missing budget leaves this currency unlimited.
 *
 * Every worker of a portfolio draws from this one allowance, on any core count. Completed atomic work can
 * overshoot it; that work remains charged and cancellation stops later operations at their polling boundaries.
 * Charges use exact atomic counters; concurrent scheduling is not reproducible.
 */
class NodeBudget private constructor(@InternalKlauseApi val allowance: NodeAllowance) {
    /** Create a solve allowance, including an already exhausted zero allowance. */
    constructor(limit: Long) : this(NodeAllowance(limit))

    /** Decision-node equivalents available to this solve. */
    val limit: Long get() = allowance.limit

    /** Completed decision-node equivalents, including cooperative overspend. */
    val spent: Long get() = allowance.spent

    /** Whether completed work has consumed this allowance or a containing allowance. */
    fun exhausted(): Boolean = allowance.exhausted()

    @InternalKlauseApi
    fun spend() = allowance.spend()

    @InternalKlauseApi
    fun spendMoves(count: Long) = allowance.spendMoves(count)

    @InternalKlauseApi
    fun decisionsLeft(): Long = allowance.decisionsLeft()

    @InternalKlauseApi
    fun movesLeft(): Long = allowance.movesLeft()

    @InternalKlauseApi
    fun trackedChild(limit: Long = Long.MAX_VALUE): NodeBudget = NodeBudget(allowance.trackedChild(limit))
}

@InternalKlauseApi
fun NodeBudget?.stopReason(stop: ExecutionControl): TerminationReason = when {
    stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
    this?.exhausted() == true -> TerminationReason.BudgetExhausted
    stop() -> TerminationReason.Cancelled
    else -> TerminationReason.BudgetExhausted
}
