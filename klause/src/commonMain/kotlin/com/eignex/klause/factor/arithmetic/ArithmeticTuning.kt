package com.eignex.klause.factor.arithmetic

// Every tuning constant of the arithmetic factors except the float margins of RealResidualMargins.kt, in one
// place so that each can be read against the others.

// Value-by-value filtering: the widest domain, and for a quotient the most operand pairs, that is enumerated.
internal const val ABS_FILTER_LIMIT: Long = 1024L
internal const val POWER_FILTER_LIMIT: Long = 256L
internal const val DIV_MOD_MAX_PAIRS: Int = 4096

// Support cells that the div/mod propagators of one state may retain together.
internal const val DIV_MOD_MAX_CACHED_CELLS: Int = 1 shl 20

// Terms of a linear row that one repair proposal samples.
internal const val LINEAR_REPAIR_SAMPLE_CAP: Int = 256

// Each scored move costs an apply and a revert; 32 pairs suffice for sum-of-bools equalities.
internal const val LINEAR_PAIR_SAMPLE_CAP: Int = 32

// Coupled discrete-real shifts along a satisfied mixed row: the variables of each kind that are paired.
internal const val REAL_ROW_COUPLED_DISCRETE_CAP: Int = 16
internal const val REAL_ROW_COUPLED_REAL_CAP: Int = 4

// Repairs proposed for one violated factor.
internal const val WIDE_DIV_MOD_MAX_REPAIRS: Int = 16
internal const val COMPARISON_CLAUSE_MAX_PRODUCT_REPAIRS: Int = 2
