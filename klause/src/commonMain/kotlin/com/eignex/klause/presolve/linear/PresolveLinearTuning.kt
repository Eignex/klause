package com.eignex.klause.presolve.linear

// Fixed non-heuristic linear presolve constants: pre-presolve finite-choice encoding threshold,
// cancellation poll bitmask, and signed-Long overflow guard.

// Finite float choices: integer domains wider than this cap skip finite-choice inference.
internal const val DEFAULT_FLOAT_CHOICE_LIMIT: Int = 4096

// Linear sub-sum aggregation cancellation poll bitmask and signed-Long arithmetic overflow guard.
internal const val SUB_SUM_CANCEL_POLL_MASK: Long = 63L
internal const val SUB_SUM_OVERFLOW_GUARD: Long = 1_000_000_000_000_000L
