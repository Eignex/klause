package com.eignex.klause.ir.linear

// Float hint and pre-check margins for exact factor comparisons: tight residual slack for accepting equality/non-
// strict bounds, and wider separation margin for rejecting or accepting strict inequalities; ambiguous points return
// undecided and fall back to exact arithmetic.
internal const val EXACT_FACTOR_FLOAT_TIGHT_MARGIN: Double = 1e-9

internal const val EXACT_FACTOR_FLOAT_SEPARATION_MARGIN: Double = 1e-6
