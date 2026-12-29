package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.pollStop

// Pays for one step of a loop and says whether to leave it. The poll reads the clock once in a while, so a loop may
// call this on every turn.
internal fun SearchContext.cancelledAfterStep(): Boolean {
    val cancellation = executionControls.cancellation
    cancellation.charge(1L)
    return cancellation.pollStop()
}
