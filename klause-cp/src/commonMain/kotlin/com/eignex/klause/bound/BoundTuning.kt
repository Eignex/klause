package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the combinatorial bounds, in one place so that each can be read against the others.

// Denominator of the Lagrangian multipliers. A power of two keeps the scaling exact and small.
internal const val LAGRANGIAN_SCALE: Long = 128L

// Work earned per pruning check by each combinatorial bound arm, matching `LpAutoConfig.ENERGETIC_OPS_PER_CHECK`
// (2^17 operations per check). Cheap bounds fit within one node's credit and run at every check; larger models
// accumulate credit across nodes and double their required grant after an incomplete attempt until the full check
// fits, never permanently skipping a factor.
@InternalKlauseApi
const val BOUND_WORK_PER_CHECK: Long = 1L shl 17
