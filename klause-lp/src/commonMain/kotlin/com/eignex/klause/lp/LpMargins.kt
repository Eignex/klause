package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi

// Every float margin of the model-facing LP layer, in one place so that each can be read against the others.

// Integer bounds of this magnitude are not derived: stays below `Long.MAX_VALUE / 2` so `Double`→`Long`
// rounding cannot overflow 64-bit signed integers.
@InternalKlauseApi
const val REAL_FBBT_CANDIDATE_LIMIT: Double = 4.0e18
