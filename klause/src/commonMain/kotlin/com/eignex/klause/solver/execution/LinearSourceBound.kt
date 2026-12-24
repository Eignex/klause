package com.eignex.klause.solver.execution

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.util.numbers.BigFraction

/** Native global bound in original objective units. */
class LinearSourceBound internal constructor(
    /** Original-unit objective bound. */
    val value: BigFraction,
    /** Minimization supplies a lower bound; maximization supplies an upper bound. */
    val sense: ObjectiveSense,
    /** Whether every feasible objective in the bound's model scope lies strictly beyond [value]. */
    val strict: Boolean,
    /** Whether the bound was derived over the explicitly widened tolerance model. */
    val toleranceEnvelope: Boolean = false,
)
