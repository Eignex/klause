package com.eignex.klause.presolve.linear

// Fixed non-heuristic linear presolve constants: pre-presolve route-selection inference limits (run during
// source routing before `PresolveConfig` is bound), cancellation poll bitmask, and signed-Long overflow guard.

// Affine real tables: exceeding input width omits those links; exceeding entry or bit caps disables the pass and
// keeps links completed so far.
internal const val REAL_TABLE_MAX_INPUTS: Int = 8
internal const val REAL_TABLE_MAX_BITS: Int = 1024
internal const val REAL_TABLE_DEFAULT_ENTRY_LIMIT: Int = 65_536

// Finite float choices: integer domains wider than this cap skip finite-choice inference.
internal const val DEFAULT_FLOAT_CHOICE_LIMIT: Int = 4096

// Linear sub-sum aggregation cancellation poll bitmask and signed-Long arithmetic overflow guard.
internal const val SUB_SUM_CANCEL_POLL_MASK: Long = 63L
internal const val SUB_SUM_OVERFLOW_GUARD: Long = 1_000_000_000_000_000L
