package com.eignex.klause.lp.relaxation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.simplexToleranceFor

// Translates a source's effective feasibility policy into the float simplex's primal feasibility tolerance.
// Exact solves use the default float simplex tolerance for guidance and certify every claim in exact arithmetic.
@InternalKlauseApi
fun SourceTolerance?.simplexFeasibilityTolerance(): Double {
    val policy = this ?: return SIMPLEX_FEASIBILITY_TOLERANCE
    if (policy.isExact) return SIMPLEX_FEASIBILITY_TOLERANCE
    return simplexToleranceFor(policy.leadingSlack())
}
