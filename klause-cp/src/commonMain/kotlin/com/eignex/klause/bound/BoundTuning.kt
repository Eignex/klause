package com.eignex.klause.bound

// Every tuning constant of the combinatorial bounds, in one place so that each can be read against the others.

// Denominator of the Lagrangian multipliers. A power of two keeps the scaling exact and small.
internal const val LAGRANGIAN_SCALE: Long = 128L
