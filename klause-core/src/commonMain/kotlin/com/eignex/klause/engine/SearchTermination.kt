package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.search.SearchStopCause

@InternalKlauseApi
fun SearchStopCause?.terminationReason(): TerminationReason = when (this) {
    SearchStopCause.Timeout -> TerminationReason.Timeout
    SearchStopCause.Cancelled -> TerminationReason.Cancelled
    SearchStopCause.WorkAllowance, SearchStopCause.CheckAllowance, SearchStopCause.DecisionAllowance,
    SearchStopCause.OperationAllowance -> TerminationReason.BudgetExhausted
    SearchStopCause.RepresentationDecline -> TerminationReason.RepresentationDeclined
    null -> TerminationReason.Unsupported
}
