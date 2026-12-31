package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of nonlinear arithmetic but its float margins, in one place so that each can be read
// against the others.

// Default Taylor series order for exact elementary bounds and cuts; fewer terms yield wider but sound outward boxes.
@InternalKlauseApi
const val DEFAULT_EXACT_TERMS: Int = 8

// Maximum scalar bit width admitted into exact LP linear estimators and McCormick cuts; wider scalars skip the cut
// and fall back to box propagation and branching.
internal const val EXACT_LP_MAX_BITS: Int = 4096

// Dyadic denominator grid (2^-32) for outward rounding of exact elementary cuts; coarser grid widens the enclosure.
internal const val EXACT_DYADIC_SCALE_DENOMINATOR: Long = 1L shl 32

// Initial row capacity of a point polish system; doubles on growth.
internal const val POLISH_INITIAL_ROWS: Int = 16

// Scalar bit width above which exact rational operations flush a cancellation checkpoint and charge word work.
internal const val EXACT_RATIONAL_CHECKPOINT_BITS: Int = 4096

// Payne-Hanek circular range reduction precision and direct-reduction threshold in binary64 bounds.
internal const val PAYNE_SCALE_BITS: Int = 1200
internal const val PAYNE_GUARD_BITS: Int = 1260
internal const val PAYNE_OUT_BITS: Int = 56
internal const val FAST_REDUCE_LIMIT: Double = 1024.0
