package com.eignex.klause.arithmetic.polynomial

// Every tuning constant of polynomial and algebraic arithmetic, in one place so that each can be read against
// the others. The caller-set limits are in `PolynomialLimits`.

// Dense storage: matrices with larger side use implicit sparse Bareiss elimination; optional matrices above the cell
// cap throw PolynomialResourceLimit(MATRIX_CELLS).
internal const val DENSE_MATRIX_SIDE: Int = 128
internal const val OPTIONAL_MATRIX_CELLS: Long = 262_144L

// Scalar bit width above which polynomial operations flush a cancellation checkpoint or advance the work meter.
internal const val POLYNOMIAL_CHECKPOINT_BITS: Int = 4096

// Steps a prepared operation runs between two yields.
internal const val POLYNOMIAL_PREPARATION_BATCH: Int = 256
internal const val ROOT_PREPARATION_BATCH: Int = 32

// Algebraic numbers: extension cache evicts the oldest entry at capacity; sign refinement falls back to exact
// algebraic-extension evaluation after these iterations; rational-candidate recovery returns null above the bit cap.
internal const val ALGEBRAIC_EXTENSION_CACHE_CAPACITY: Int = 32
internal const val ALGEBRAIC_SIGN_REFINEMENTS: Int = 8
internal const val MAX_RATIONAL_CANDIDATE_BITS: Long = 2048L
