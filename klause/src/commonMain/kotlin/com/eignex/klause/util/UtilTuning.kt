package com.eignex.klause.util

// The tuning constants of the shared utilities, in one place so that each can be read against the others. Facts of
// binary64 are in `Binary64.kt`, and the error terms and series bounds of `MeasuredReal` stay beside its error
// analysis.

// Cooperative construction: the elements visited between two yields.
internal const val CONSTRUCTION_BATCH_SIZE: Int = 256

// Contiguous column promotion. Bound both the overlapping allocation and the extra capacity retained if the
// column later empties.
internal const val COLUMN_PROMOTION_MAX_BYTES: Int = 4_096

// The equilibration passes the LP engine runs by default.
internal const val DEFAULT_EQUILIBRATION_PASSES: Int = 4

// Every nonzero magnitude inside [0.2, 5] leaves a matrix unscaled.
internal const val NO_SCALING_MIN_MAGNITUDE: Double = 0.2
internal const val NO_SCALING_MAX_MAGNITUDE: Double = 5.0

// Sharing memory observation: the default work and scratch entries of one sample.
internal const val SHARING_MEMORY_DEFAULT_WORK: Long = 32_768L
internal const val SHARING_MEMORY_DEFAULT_SCRATCH_ENTRIES: Int = 4_096

// Dense storage: the coefficient slots of a dense univariate polynomial.
internal const val DENSE_COEFFICIENT_SLOTS: Int = 65_536
