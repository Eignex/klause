package com.eignex.klause.util

// The tuning constants of the shared utilities, in one place so that each can be read against the others. Facts of
// binary64 are in `Binary64.kt`, and the error terms and series bounds of `MeasuredReal` stay beside its error
// analysis.

// Cooperative construction: the elements visited between two yields.
internal const val CONSTRUCTION_BATCH_SIZE: Int = 256

// Contiguous column promotion. Covers up to 1M byte-column or 256K int-column variables in flat arrays
// without paged double-indirection while still capping overlapping copy bytes on very large sparse models.
internal const val COLUMN_PROMOTION_MAX_BYTES: Int = 1_048_576

// The equilibration passes the LP engine runs by default before stopping the scaling loop.
internal const val DEFAULT_EQUILIBRATION_PASSES: Int = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
internal const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2
internal const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0

// Dense storage: univariate polynomials with more coefficient slots use sparse storage instead.
internal const val DENSE_COEFFICIENT_SLOTS: Int = 65_536
