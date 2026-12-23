package com.eignex.klause.solver.validation

// Every float margin of witness validation, in one place so that each can be read against the others.

// Relative slack between an arm's claimed objective and the one re-evaluated from its assignment.
internal const val OBJECTIVE_CLAIM_TOLERANCE: Double = 1e-6

// Relative error up to which an evaluated objective is reported as a binary64 number.
internal const val MAX_OBJECTIVE_ERROR: Double = 1e-9
