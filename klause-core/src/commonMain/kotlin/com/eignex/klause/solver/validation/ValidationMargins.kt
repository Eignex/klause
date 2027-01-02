package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.MeasuredReal
import com.eignex.util.numbers.BigFraction

// Every float margin of witness validation, in one place so that each can be read against the others.

// Relative slack between an arm's claimed objective and the one re-evaluated from its assignment: 10x the LP
// feasibility tolerance (1e-6 at the default 1e-7), tolerating binary64 summation drift across workers. Exceeding
// rejects the candidate witness.
@InternalKlauseApi
fun objectiveClaimTolerance(feasibilityTolerance: Double): Double = 10.0 * feasibilityTolerance

// Relative error up to which an exact-evaluated objective is reported as a binary64 number (9 significant digits,
// well inside the default 1e-7 feasibility tolerance and far above binary64 rounding). Exceeding declines the
// numerical witness as unreportable.
@InternalKlauseApi
const val MAX_OBJECTIVE_ERROR: Double = 1e-9

// Margin a strict real row keeps from its bound under a positive tolerance (10x the default 1e-7 tolerance),
// and the share of it (1/10) that caps the slack the row is granted beyond that margin so binary64 rounding
// cannot turn a strict inequality into a non-strict one.
internal val STRICT_REAL_MARGIN: BigFraction = BigFraction.of(1L, 1_000_000L)

@InternalKlauseApi
val STRICT_MARGIN_SLACK_FRACTION: BigFraction = BigFraction.of(1L, 10L)
internal val STRICT_MARGIN_SLACK_SHARE: MeasuredReal = MeasuredReal.of(STRICT_MARGIN_SLACK_FRACTION)
