package com.eignex.klause.presolve.linear

// Every tuning constant of the linear presolve passes, in one place so that each can be read against the
// others.

// Affine elimination.
internal const val RESIDUE_DOMAIN_SPAN_CAP: Int = 1024
internal const val AFFINE_WIDE_FILL_IN: Int = 64
internal const val FOLD_ABSORB_CAP: Int = 16
internal const val AFFINE_FILL_IN_BUDGET: Long = 300_000L
internal const val AFFINE_SCAN_ABORT: Int = 200_000

// Work units per scanned factor, tested term or folded fill-in entry, relative to one simplex operation.
internal const val AFFINE_WORK_WEIGHT: Long = 10L

// Affine real tables.
internal const val REAL_TABLE_MAX_INPUTS: Int = 8
internal const val REAL_TABLE_MAX_BITS: Int = 1024

// Finite float choices.
internal const val DEFAULT_FLOAT_CHOICE_LIMIT: Int = 4096

// Dependent equalities: reading a row or converting one coefficient to exact form, in simplex-operation
// units. Elimination steps keep the lattice weight, which prices big-integer arithmetic.
internal const val EQUALITY_ROW_READ_WORK_WEIGHT: Long = 45L

// Linear sub-sum aggregation.
internal const val SUB_SUM_MAX_SCAN_WORK: Long = 1_000_000L
internal const val SUB_SUM_SCAN_WORK_PER_TERM: Long = 8L
internal const val SUB_SUM_CANCEL_POLL_MASK: Long = 63L
internal const val SUB_SUM_MAX_SPARSE_WIDTH: Int = 4096
internal const val SUB_SUM_MAX_RATIOS: Int = 8
internal const val SUB_SUM_MAX_SCALE: Long = 4L
internal const val SUB_SUM_SPARSE_WORK_PER_TERM: Long = 128L
internal const val SUB_SUM_OVERFLOW_GUARD: Long = 1_000_000_000_000_000L

// Singleton inequality projection.
internal const val PROJECTION_WORK_WEIGHT: Long = 10L
