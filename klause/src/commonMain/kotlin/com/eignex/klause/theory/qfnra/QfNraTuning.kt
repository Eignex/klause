package com.eignex.klause.theory.qfnra

// Every tuning constant of the nonlinear real theory, in one place so that each can be read against the others.

// Widest scalar an exact spatial LP admits.
internal const val MAX_EXACT_SPATIAL_LP_BITS: Int = 4096

// Work of the optional bound discovery that precedes exact completion.
internal const val INITIAL_POLYNOMIAL_BOUND_WORK: Long = 65_536L

// Witness probe: its work, the formulas it admits, and the queries, proposals and passes it makes.
internal const val MAX_WITNESS_WORK: Long = 65_536L
internal const val MAX_WITNESS_REALS: Int = 32
internal const val MAX_WITNESS_BOOLS: Int = 64
internal const val MAX_WITNESS_ATOMS: Int = 128
internal const val MAX_WITNESS_TERMS: Int = 2048
internal const val MAX_WITNESS_DEGREE: Int = 8
internal const val MAX_WITNESS_BITS: Int = 4096
internal const val MAX_WITNESS_AXES: Int = 32
internal const val MAX_WITNESS_PROPOSALS: Int = 64
internal const val MAX_WITNESS_PASSES: Int = 4
