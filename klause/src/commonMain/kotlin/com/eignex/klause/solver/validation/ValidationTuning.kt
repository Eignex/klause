package com.eignex.klause.solver.validation

// Every tuning constant of witness validation that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `ValidationMargins.kt`.

// Visits between cancellation polls: of a numerical point check, of an exact point check, of a recession check, and
// of finite-point restriction/root checks.
internal const val NUMERICAL_POINT_POLL_BATCH: Int = 64
internal const val SOURCE_POINT_POLL_BATCH: Int = 64
internal const val RECESSION_POLL_BATCH: Int = 64
internal const val FINITE_POINT_POLL_STRIDE: Int = 2048

// Widest dyadic exponent, in bits, evaluated by repeated square roots; wider or non-dyadic exponents fall back to
// the rational-power function table.
internal const val SHORT_EXPONENT_BITS: Int = 6

// Exact powers of a witness stay within this many bits; exceeding declines witness product/power checks and falls
// back to a float interval for polynomial bounds (which rejects recession checks).
internal const val EXACT_WITNESS_POWER_BITS: Long = 1L shl 16

// Transcendental source enclosure refinement: starts at SOURCE_ENCLOSURE_INITIAL_TERMS and doubles up to
// SOURCE_ENCLOSURE_TERMS; exceeding rethrows RealCertificationUnavailable.
internal const val SOURCE_ENCLOSURE_INITIAL_TERMS: Int = 16
internal const val SOURCE_ENCLOSURE_TERMS: Int = 128

// Fixed series term count for exact logarithm witness validation; if the resulting interval is too wide, validation
// declines the witness.
internal const val LOGARITHM_VALIDATION_TERMS: Int = 18

// Series term ladder for exact circular-function witness validation; stops at the final entry even if still wider
// than targetWidth.
internal val CIRCULAR_VALIDATION_TERMS: List<Int> = listOf(16, 32, 64)

// Exact rational-power logarithm comparison: starting term count (doubles each step) and fixed arithmetic work cap;
// exceeding work catches TranscendentalResourceLimit and returns null, declining the witness.
internal const val RATIONAL_POWER_INITIAL_TERMS: Int = 8
internal const val RATIONAL_POWER_MAX_WORK: Long = 100_000L
