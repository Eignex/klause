package com.eignex.klause.backtrack.lp

// Every tuning constant with which the backtracking search uses the LP, in one place so that each can be read
// against the others. The float margins are in `LpGuidanceMargins.kt`.

// The per-decision scan is O(vars); above this variable count LP branching is skipped and the CP selector runs.
internal const val LP_BRANCH_SCAN_CAP: Int = 8192

// Best-bound tree search: exceeding LB_TREE_BUDGET ends root primal tree search and returns the best seed found;
// exceeding ROOT_CRASH_WORK_LIMIT stops crash-basis construction and starts from the current/standard basis.
internal const val LB_TREE_BUDGET: Long = 256L
internal const val ROOT_CRASH_WORK_LIMIT: Long = 100_000L

// Directional history: observations beyond depth or candidate/column caps are ignored, keeping baseline ordering.
internal const val DIRECTIONAL_HISTORY_MAX_DEPTH: Int = 128
internal const val DIRECTIONAL_HISTORY_MAX_CANDIDATES: Int = 8192

// Passive directional collection caps per LpHints instance; once exhausted, passive sampling stops for the solve
// and baseline ordering runs.
internal const val PASSIVE_COLLECTION_MAX_CHECKS: Int = 128
internal const val PASSIVE_COLLECTION_MAX_SELECTIONS: Int = 32

// Checked directional history: the divisor of the engine's solve work its probes may spend, the work charged per
// target and per bound compared, and the least allowance a probe starts with and the most it gets. Exceeding skips
// checked-history probing and keeps baseline variable/value order.
internal const val CHECKED_HISTORY_WORK_SHARE: Long = 32L
internal const val CHECKED_HISTORY_TARGET_WORK: Long = 8L
internal const val CHECKED_HISTORY_BOUND_WORK: Long = 4L
internal const val CHECKED_HISTORY_MIN_WORK: Long = 16_384L
internal const val CHECKED_HISTORY_MAX_WORK: Long = 125_000L

// Feasibility pump: exceeding rounds or restarts ends the pump and returns null; exceeding storage caps declines
// caching/reusing pump relaxation preparation and rebuilds per step.
internal const val PUMP_ROUNDS: Int = 20
internal const val PUMP_MAX_RESTARTS: Int = 8

// Flips per perturbation are this plus a random amount up to it.
internal const val PUMP_MIN_FLIP: Int = 3
internal const val PUMP_ASSEMBLY_MAX_STORAGE_UNITS: Long = 262_144L
internal const val PUMP_COMPONENT_STORAGE_BYTES: Long = 16L * 1024 * 1024
