package com.eignex.klause.formats.smtlib

import com.eignex.klause.engine.LEADING_SEARCH_SHARE
import com.eignex.klause.engine.SearchAdvance
import com.eignex.klause.theory.smt.SmtIncrementalQueryControls
import com.eignex.klause.theory.smt.SmtProbeLimits
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

// Runs the session on its script before anything else reads it. The turn ends with an answer, at the first of [limits],
// at OPENING_NODE_BUDGET_SHARE of a shared node budget, or once the session had LEADING_SEARCH_SHARE of what [controls]
// leave the whole solve in time, work or decisions. Moving the script into the session counts for all but [limits],
// which are about the search. A turn that reaches a limit leaves the session paused, so a portfolio can go on with it.
// One that runs out of time or work does not finish the step it is in, since the relaxation of a large script alone
// can take many times the share.
internal fun SmtLiveSession.takeOpeningTurn(
    controls: SmtIncrementalQueryControls,
    limits: SmtProbeLimits = SmtProbeLimits.Handoff,
) {
    val began = TimeSource.Monotonic.markNow()
    val end = controls.cancellation.shorten(LEADING_SEARCH_SHARE)
    val nodesLeft = controls.nodeBudget?.let { (it.limit - it.spent).coerceAtLeast(0L) } ?: Long.MAX_VALUE
    val maxBudgetDecisions = if (nodesLeft == Long.MAX_VALUE) Long.MAX_VALUE else nodeBudgetShareOf(nodesLeft)
    val maxDecisions = minOf(limits.maxDecisions, maxBudgetDecisions, shareOf(controls.maxDecisions))
    val maxWork = if (controls.workLimit > 0L) shareOf(controls.workLimit) else Long.MAX_VALUE
    val maxSearchWork = if (limits.workLimit > 0L) limits.workLimit else Long.MAX_VALUE
    val spent = ExecutionControl { end() || work >= maxWork || searchWork >= maxSearchWork }
    val pause = { spent() || decisions >= maxDecisions || refinements >= limits.maxRefinements }
    // A descent pauses at each model as well.
    do {
        val state = advance(controls.cancellation, spent, pause)
    } while (state == SmtLiveState.Paused && !pause())
    opening = SearchAdvance(began.elapsedNow().inWholeNanoseconds, nodeWork, began)
}

// Runs the session to its end where no worker took it over, as when nothing else can hold the script, and tells whether
// an answer came of that. All it spends counts against [controls].
internal fun SmtLiveSession.finishAlone(controls: SmtIncrementalQueryControls): Boolean {
    val spent = ExecutionControl {
        (controls.workLimit > 0L && work >= controls.workLimit) || decisions >= controls.maxDecisions
    }
    if (isResumable && claim()) {
        do {
            val state = advance(controls.cancellation, spent) { spent() }
        } while (state == SmtLiveState.Paused && !spent())
    }
    return result().status != "unknown"
}

// At least one unit, so that the turn starts.
private fun shareOf(limit: Long): Long =
    if (limit == Long.MAX_VALUE) limit else (LEADING_SEARCH_SHARE * limit).toLong().coerceAtLeast(1L)

// Zero when the shared node budget is already exhausted; otherwise at least one decision so the turn starts.
private fun nodeBudgetShareOf(remaining: Long): Long =
    if (remaining <= 0L) 0L else (OPENING_NODE_BUDGET_SHARE * remaining).toLong().coerceAtLeast(1L)
