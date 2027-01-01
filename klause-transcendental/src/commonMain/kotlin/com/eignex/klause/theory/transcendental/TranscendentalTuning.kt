package com.eignex.klause.theory.transcendental

// Every tuning constant of the transcendental theory, in one place so that each can be read against the others.

// Splits of a search: the depth of the first pass and the depth each later pass adds. Exceeding truncates the
// current pass and deepens on the next pass without an upper bound.
internal const val INITIAL_SPLIT_DEPTH: Int = 2
internal const val SPLIT_DEPTH_STEP: Int = 2

// Series terms allowed per comparison on the first deepening pass; each later pass doubles it up to
// ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2.
internal const val INITIAL_COMPARISON_TERMS: Int = 32

// Maximum spatial B&B nodes spent on one Boolean region; exceeding retires spatial search on that region and hands
// off to exact completion or outer box splitting.
internal const val MAX_REGION_LP_NODES: Int = 24

// Halvings of the way from a relaxation point to the incumbent; exceeding returns null and falls back to rounding,
// exact completion, or box splitting.
internal const val INCUMBENT_INTERPOLATION_STEPS: Int = 8

// Work budget for recognizing fixed algebraic arguments in transcendental relaxations; exceeding keeps the general
// relaxation node.
internal const val FIXED_ALGEBRAIC_ARGUMENT_WORK: Long = 8192L
