package com.eignex.klause.arithmetic.transcendental

// Every tuning constant of transcendental arithmetic, in one place so that each can be read against the others.

// Scalar bit width above which transcendental operations flush a cancellation checkpoint and charge word work.
internal const val TRANSCENDENTAL_CHECKPOINT_BITS: Int = 4096

// Payne-Hanek circular range reduction precision and direct-reduction threshold in binary64 bounds.
internal const val PAYNE_SCALE_BITS: Int = 1200
internal const val PAYNE_GUARD_BITS: Int = 1260
internal const val PAYNE_OUT_BITS: Int = 56
internal const val FAST_REDUCE_LIMIT: Double = 1024.0
