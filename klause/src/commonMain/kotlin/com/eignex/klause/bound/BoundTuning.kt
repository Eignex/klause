package com.eignex.klause.bound

// Every tuning constant of the combinatorial bounds, in one place so that each can be read against the others.

// Larger factors are skipped entirely and cost nothing, which the auto-config cadence estimate relies on.
internal const val ENERGETIC_MAX_TASKS: Int = 256

internal const val FLOW_MAX_TASKS: Int = 512

// Denominator of the Lagrangian multipliers. A power of two keeps the scaling exact and small.
internal const val LAGRANGIAN_SCALE: Long = 128L

// All-different blocks of the Lagrangian bound: the variables and values of one block, and the variables of all.
internal const val LAGRANGIAN_MAX_BLOCK_VARS: Int = 64
internal const val LAGRANGIAN_MAX_BLOCK_VALUES: Int = 512
internal const val LAGRANGIAN_MAX_TOTAL_VARS: Int = 256
