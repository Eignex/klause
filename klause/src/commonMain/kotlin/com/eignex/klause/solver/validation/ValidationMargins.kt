package com.eignex.klause.solver.validation

import com.eignex.klause.util.MeasuredReal
import com.eignex.util.numbers.BigFraction

// Every float margin of witness validation, in one place so that each can be read against the others.

// Relative slack between an arm's claimed objective and the one re-evaluated from its assignment.
internal const val OBJECTIVE_CLAIM_TOLERANCE: Double = 1e-6

// Relative error up to which an evaluated objective is reported as a binary64 number.
internal const val MAX_OBJECTIVE_ERROR: Double = 1e-9

// Margin a strict real row keeps from its bound under a positive tolerance, and the share of it that caps the slack
// the row is granted beyond that margin.
internal val STRICT_REAL_MARGIN: BigFraction = BigFraction.of(1L, 1_000_000L)
internal val STRICT_MARGIN_SLACK_SHARE: MeasuredReal = MeasuredReal.of(BigFraction.of(1L, 10L))
