package com.eignex.klause.factor.arithmetic

import com.eignex.klause.InternalKlauseApi

// Every tuning constant of the arithmetic factors except the float margins of RealResidualMargins.kt, in one
// place so that each can be read against the others.

// Value-by-value filtering: above these domain spans or operand-pair counts, propagators skip hole enumeration and
// keep interval bounds propagation, resuming enumeration once domains narrow.

@InternalKlauseApi
const val ABS_FILTER_LIMIT: Long = 1024L

@InternalKlauseApi
const val POWER_FILTER_LIMIT: Long = 256L

@InternalKlauseApi
const val DIV_MOD_MAX_PAIRS: Int = 4096

// Terms of a linear row that one repair proposal samples; wider rows are sampled randomly up to this count.
@InternalKlauseApi
const val LINEAR_REPAIR_SAMPLE_CAP: Int = 256

// Each scored move costs an apply and a revert; 32 pairs suffice for sum-of-bools equalities. Excess pairs are
// sampled randomly.
@InternalKlauseApi
const val LINEAR_PAIR_SAMPLE_CAP: Int = 32

// Coupled discrete-real shifts along a satisfied mixed row: extra variables beyond these caps are not paired in one
// proposal.
@InternalKlauseApi
const val REAL_ROW_COUPLED_DISCRETE_CAP: Int = 16

@InternalKlauseApi
const val REAL_ROW_COUPLED_REAL_CAP: Int = 4

// Repairs proposed for one violated factor; further repairs for that call are skipped once reached.
@InternalKlauseApi
const val WIDE_DIV_MOD_MAX_REPAIRS: Int = 16

@InternalKlauseApi
const val COMPARISON_CLAUSE_MAX_PRODUCT_REPAIRS: Int = 2
