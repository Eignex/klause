package com.eignex.klause.arithmetic.polynomial

// Every tuning constant of polynomial and algebraic arithmetic, in one place so that each can be read against
// the others. The caller-set limits are in `PolynomialLimits`.

// Dense storage: the coefficient slots of a dense univariate polynomial, the side of an elimination matrix, and the
// cells an optional matrix may take under the automatic limit.
internal const val DENSE_COEFFICIENT_SLOTS: Int = 65_536
internal const val DENSE_MATRIX_SIDE: Int = 128
internal const val OPTIONAL_MATRIX_CELLS: Long = 262_144L

// Steps a prepared operation runs between two yields.
internal const val POLYNOMIAL_PREPARATION_BATCH: Int = 256
internal const val ROOT_PREPARATION_BATCH: Int = 32

// Algebraic numbers.
internal const val ALGEBRAIC_EXTENSION_CACHE_CAPACITY: Int = 32
internal const val ALGEBRAIC_SIGN_REFINEMENTS: Int = 8
internal const val MAX_RATIONAL_CANDIDATE_BITS: Long = 2048L
