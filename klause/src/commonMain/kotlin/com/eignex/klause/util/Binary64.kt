package com.eignex.klause.util

// Facts of binary64 arithmetic. Margins that depend on a solver's own tolerances live with that solver.

// Unit roundoff `2⁻⁵³`: the largest relative error of one correctly rounded operation.
internal const val UNIT_ROUNDOFF: Double = 1.1102230246251565e-16

// Smallest positive normal value; below it a value loses leading digits.
internal const val MIN_NORMAL: Double = 2.2250738585072014e-308
