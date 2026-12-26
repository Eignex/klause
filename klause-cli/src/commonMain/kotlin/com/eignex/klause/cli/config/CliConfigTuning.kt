package com.eignex.klause.cli.config

// Every tuning constant of the CLI configuration, in one place so that each can be read against the others.

// Presolve budget. A flat allowance is most of a short budget and a rounding error on a long one, so the phase
// scales with the run it precedes.
internal const val DEFAULT_PRESOLVE_BUDGET_FRACTION: Double = 0.1

// Backstop for a run without `-t`, which has no total to take a share of.
internal const val DEFAULT_PRESOLVE_BUDGET_MS: Long = 5000L

// Floor for very short `-t` budgets so a 10% slice still buys a pass on a medium model without clamping
// 5-50 s runs to MAX_PRESOLVE_BUDGET_SHARE (25%).
internal const val MIN_PRESOLVE_BUDGET_MS: Long = 500L

// Applied after the floor, so on a short `-t` the floor never takes the whole time limit from search.
internal const val MAX_PRESOLVE_BUDGET_SHARE: Double = 0.25

// Calibrated as the median weighted work per millisecond of uncapped presolves lasting at least a second;
// shorter runs are dominated by warm-up no unit can charge.
internal const val PRESOLVE_WORK_PER_MS: Long = 275_000L

// Source options.
internal const val MAX_SEMANTIC_DECIMAL_SCALE: Long = 10000L
