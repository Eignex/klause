package com.eignex.klause.theory.transcendental

// Every tuning constant of the transcendental theory, in one place so that each can be read against the others.

// Splits of a search: the depth of the first pass and the depth each later pass adds.
internal const val INITIAL_SPLIT_DEPTH: Int = 2
internal const val SPLIT_DEPTH_STEP: Int = 2

// Series terms allowed per comparison on the first deepening pass; each later pass doubles it.
internal const val INITIAL_COMPARISON_TERMS: Int = 32

internal const val MAX_REGION_LP_NODES: Int = 24

// Halvings of the way from a relaxation point to the incumbent.
internal const val INCUMBENT_INTERPOLATION_STEPS: Int = 8
