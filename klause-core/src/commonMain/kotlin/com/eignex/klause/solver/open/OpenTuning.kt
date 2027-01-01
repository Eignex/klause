package com.eignex.klause.solver.open

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl

// Every tuning constant of open-model binding and publication, in one place so that each can be read against the
// others.

// Polls one publication may spend narrowing its algebraic values; unsettled coordinates publish their enclosure
// midpoint and are listed in undeterminedReals without changing the exact values or verdict.
private const val PUBLICATION_NARROWING_POLLS: Int = 1 shl 16

// A private bound on the arithmetic one publication spends narrowing, apart from any search or verdict allowance, so
// narrowing neither debits a search nor depends on a token that has already stopped.
@InternalKlauseApi
fun publicationNarrowing(): ExecutionControl {
    var polls = 0
    return ExecutionControl { ++polls > PUBLICATION_NARROWING_POLLS }
}
