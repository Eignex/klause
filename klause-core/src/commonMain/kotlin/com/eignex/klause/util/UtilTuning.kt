package com.eignex.klause.util

import com.eignex.klause.InternalKlauseApi

// The tuning constants of the shared utilities, in one place so that each can be read against the others. Facts of
// binary64 are in `Binary64.kt`, and the error terms and series bounds of `MeasuredReal` stay beside its error
// analysis.

// Cooperative construction: the elements visited between two yields.
@InternalKlauseApi
const val CONSTRUCTION_BATCH_SIZE: Int = 256

// Contiguous column promotion. Covers up to 1M byte-column or 256K int-column variables in flat arrays
// without paged double-indirection while still capping overlapping copy bytes on very large sparse models.
@InternalKlauseApi
const val COLUMN_PROMOTION_MAX_BYTES: Int = 1_048_576

// The equilibration passes the LP engine runs by default before stopping the scaling loop.
@InternalKlauseApi
const val DEFAULT_EQUILIBRATION_PASSES: Int = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
@InternalKlauseApi
const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2

@InternalKlauseApi
const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0

// Dense storage: univariate polynomials with more coefficient slots use sparse storage instead.
@InternalKlauseApi
const val DENSE_COEFFICIENT_SLOTS: Int = 65_536

// A scan without worker polling uses the same interval between live checks as a bound worker.
internal const val STOP_POLL_INTERVAL = 1_024

// Bound the delay to the next clock read by both calls and charged work.
internal const val POLL_STRIDE_CALLS = 64
internal const val POLL_STRIDE_UNITS = 4_096L

// Arithmetic batches debit locally until the quantum expires or the operation exits.
@InternalKlauseApi
const val ARITHMETIC_QUANTUM = 8_192
internal const val ARITHMETIC_RESERVATION = 32_768

// Scalar scans amortize admission across visits. A large visit must still check for a stop between batches.
internal const val SCAN_RESERVATION = 65_536
internal const val SCAN_GRANTS_PER_CHECK = 64
