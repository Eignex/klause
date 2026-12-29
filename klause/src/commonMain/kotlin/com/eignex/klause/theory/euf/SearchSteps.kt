package com.eignex.klause.theory.euf

import com.eignex.klause.solver.search.ComponentCheck
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.pollStop

// Pays for one step of a loop and says whether to leave it. The poll reads the clock once in a while, so a loop may
// call this on every turn.
internal fun SearchContext.cancelledAfterStep(): Boolean {
    val cancellation = executionControls.cancellation
    cancellation.charge(1L)
    return cancellation.pollStop()
}

// Checks the indices below [count], which may grow meanwhile, and goes on past what a check publishes. [check] answers
// null when it published nothing. A result that ends the leaf check also ends the pass.
internal inline fun publishAll(count: () -> Int, check: (Int) -> ComponentCheck?): ComponentCheck? {
    var published: ComponentCheck? = null
    var index = 0
    while (index < count()) {
        val result = check(index++) ?: continue
        if (result !is ComponentCheck.Feasible) return result
        published = result
    }
    return published
}
