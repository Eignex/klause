package com.eignex.klause.solver.resources

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun NodeBudget?.stopReason(stop: ExecutionControl): TerminationReason = when {
    stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
    this?.exhausted() == true -> TerminationReason.BudgetExhausted
    stop() -> TerminationReason.Cancelled
    else -> TerminationReason.BudgetExhausted
}
