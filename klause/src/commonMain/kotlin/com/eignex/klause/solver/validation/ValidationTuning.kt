package com.eignex.klause.solver.validation

// Every tuning constant of witness validation that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `ValidationMargins.kt`.

// Visits between cancellation polls: of a numerical point check, of an exact point check, and of a recession check.
internal const val NUMERICAL_POINT_POLL_BATCH: Int = 64
internal const val SOURCE_POINT_POLL_BATCH: Int = 64
internal const val RECESSION_POLL_BATCH: Int = 64

// Widest dyadic exponent, in bits, evaluated by repeated square roots.
internal const val SHORT_EXPONENT_BITS: Int = 6

// Exact powers of a witness stay within this many bits.
internal const val EXACT_WITNESS_POWER_BITS: Long = 1L shl 16

// Most terms an enclosure of a transcendental source value is refined to.
internal const val SOURCE_ENCLOSURE_TERMS: Int = 128
