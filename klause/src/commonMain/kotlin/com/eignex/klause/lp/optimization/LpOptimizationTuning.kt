package com.eignex.klause.lp.optimization

// Every tuning constant of LP optimization, in one place so that each can be read against the others.

// Allocation modeled for directional probes, per unit of numerical and of certificate work.
internal const val PROBE_NUMERICAL_BYTES_PER_WORK: Long = 32L
internal const val PROBE_CERTIFICATE_BYTES_PER_WORK: Long = 16L

// Root cut loop of the numerical LP.
internal const val NUM_ROOT_CUT_ROUNDS: Int = 6
internal const val NUM_MAX_CUTS_PER_ROUND: Int = 24
internal const val NUM_MAX_ROOT_CUTS: Int = 128
internal const val NUM_ROOT_CUT_WORK_LIMIT: Long = 2_000_000L
internal const val NUM_ROOT_ROUND_WORK_LIMIT: Long = 400_000L
