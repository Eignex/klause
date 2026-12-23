package com.eignex.klause.lp.relaxation

// Every tuning constant of relaxation assembly, in one place so that each can be read against the others.

// Per-hull dense-tableau caps. LpAutoConfig's size guard shares them, so it estimates each enabled hull against the
// same thresholds the builders skip at.

// Gating on candidate arcs (LP columns) rather than nodes lets large sparse routing graphs through.
internal const val MAX_CIRCUIT_ARCS: Int = 1024

// Widest knapsack row Boolean RLT multiplies out; each adds O(width) product columns.
internal const val MAX_RLT_ROW: Int = 8

internal const val MAX_RLT_COLUMNS: Int = 256

// Latest deadline − earliest start.
internal const val MAX_TI_HORIZON: Int = 512

// `x_{i,t}` columns per time-indexed Cumulative.
internal const val MAX_TI_COLS: Int = 4096

// Cumulative and makespan rows.
internal const val MAX_CUMULATIVE_ROW_TASKS: Int = 1024

// Tasks a makespan variable must dominate before its row is worth emitting.
internal const val MIN_MAKESPAN_COVER: Int = 2

// Rows per scheduling factor, for the highest-coverage makespan variables.
internal const val MAX_MAKESPAN_VARS: Int = 4

// Relaxations per harvested makespan link. A FIFO pass relaxes each link at most once per round and a chain
// of k links settles within k rounds; as a total, only re-improved links spend it.
internal const val MAKESPAN_LINK_ROUNDS: Long = 64L
