package com.eignex.klause.portfolio

// Every tuning constant of the portfolio that its options do not hold, in one place so that each can be read
// against the others.

// The share of the time a run has left that its arms' next segments may take together; see `Portfolio.segmentToken`.
internal const val SEGMENT_REMAINING_SHARE: Double = 0.5

// Least work of a segment under a node budget.
internal const val MIN_TURN_WORK: Long = 512L

// Share of an arm's time that checking its candidates may take.
internal const val CANDIDATE_CHECK_SHARE: Double = 0.2

// Slices one auxiliary incumbent trial may spend: its search work, its search time and its preparation time.
internal const val AUXILIARY_SEARCH_WORK_ALLOWANCES: Int = 12
internal const val AUXILIARY_SEARCH_TIME_ALLOWANCES: Int = 4
internal const val AUXILIARY_PREPARATION_ALLOWANCES: Int = 12

// Beta(1, 1): uniform, so an arm with no evidence is as likely as any to be the best.
internal const val ARM_PRIOR: Double = 1.0

// Odds of success to failure of a family's prior: neutral is Beta(1, 1), lean Beta(2, 1), favoured Beta(3, 1).
internal const val FAMILY_NEUTRAL_ODDS: Double = 1.0
internal const val FAMILY_LEAN_ODDS: Double = 2.0
internal const val FAMILY_FAVOURED_ODDS: Double = 3.0

// Segments after which a family's evidence counts half as much.
internal const val FAMILY_HALF_LIFE: Double = 4.0

// Shared clause pool: its size, one reclamation pass, and the glue filter on what an arm exports.
internal const val SHARED_CLAUSE_POOL_CAP: Int = 50_000
internal const val CLAUSE_RECLAMATION_WORK: Long = 4_000_000L
internal const val CLAUSE_RECLAMATION_SCRATCH: Int = 2_000_000
internal const val CLAUSE_SHARE_MAX_LBD: Int = 6
internal const val CLAUSE_SHARE_MAX_LEN: Int = 12

// Shared cut pool.
internal const val SHARED_CUT_POOL_CAP: Int = 4096
