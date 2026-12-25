package com.eignex.klause.theory.qfnra

// Every tuning constant of the nonlinear real theory, in one place so that each can be read against the others.

// Widest scalar an exact spatial LP admits; wider scalars return Unavailable and fall back to exact CAD.
internal const val MAX_EXACT_SPATIAL_LP_BITS: Int = 4096

// Work of the optional bound discovery that precedes exact completion; exceeding returns empty envelope bounds and
// exact completion proceeds without them.
internal const val INITIAL_POLYNOMIAL_BOUND_WORK: Long = 65_536L

// Witness probe and fast refuters: formulas or runs exceeding any cap skip fast refutation/probing and fall through
// to complete Boolean-region enumeration and Collins CAD.
internal const val MAX_WITNESS_WORK: Long = 65_536L
internal const val MAX_WITNESS_ATOMS: Int = 128
internal const val MAX_WITNESS_TERMS: Int = 2048
internal const val MAX_WITNESS_DEGREE: Int = 8
internal const val MAX_WITNESS_BITS: Int = 4096
internal const val MAX_WITNESS_AXES: Int = 32
internal const val MAX_WITNESS_PROPOSALS: Int = 64
internal const val MAX_WITNESS_PASSES: Int = 4

// Coalesced internal yields and work per QfNraQuery.next() step; exceeding returns null and resumes on next().
internal const val QFNRA_STEP_MAX_PAUSES: Int = 8192
internal const val QFNRA_STEP_MAX_WORK: Long = 32768L

// Single-row active-set guesses tried in convex quadratic optimum and recession shortcuts; later rows fall back to
// exact objective image or continued enumeration.
internal const val QUADRATIC_ACTIVE_ROW_GUESSES: Int = 64

// Maximum entries retained in a ProjectionSubresultantCache shared across B&B nodes; once full, existing root
// entries stay cached and further results are computed without inserting.
internal const val MAX_SHARED_SUBRESULTANT_ENTRIES: Int = 16_384
