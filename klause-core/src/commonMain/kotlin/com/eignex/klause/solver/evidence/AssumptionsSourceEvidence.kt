package com.eignex.klause.solver.evidence

import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.solution.Assumptions
import com.eignex.util.numbers.BigFraction

/** Exact explicit invocation pins in original coordinates; derived restrictions need separate justifications. */
fun Assumptions.sourceCondition(): SourceCondition {
    val integers = ints.mapKeys { (id, _) -> SourceCoordinate(SourceCoordinate.Kind.Integer, id) }
        .mapValues { (_, value) -> BigFraction.ofLong(value) }
    return SourceCondition(bools, integers, integers)
}
