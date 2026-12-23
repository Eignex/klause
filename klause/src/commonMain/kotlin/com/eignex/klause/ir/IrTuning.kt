package com.eignex.klause.ir

// Every tuning constant of the model representation, in one place so that each can be read against the others.

// Structural keys.
internal const val STRUCTURAL_KEY_INITIAL_CAPACITY: Int = 16

// Above this arity the index sort switches from allocation-free insertion sort to the packed sort: a
// high-arity factor's key is rebuilt for every incident variable each refinement round, where a quadratic
// sort would dominate presolve.
internal const val INDEX_SORT_INSERTION_MAX: Int = 32

// Tolerance row scaling.
internal const val TOLERANCE_SCALE_INITIAL_ENTRIES: Int = 16
