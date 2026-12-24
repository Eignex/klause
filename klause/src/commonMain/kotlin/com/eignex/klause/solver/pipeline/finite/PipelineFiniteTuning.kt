package com.eignex.klause.solver.pipeline.finite

// Every tuning constant of the finite route, in one place so that each can be read against the others.

// Models on which the default portfolio may start with weighted cores.
internal const val WEIGHTED_CORE_COLUMNS: Int = 16_384
internal const val WEIGHTED_CORE_FACTORS: Int = 16_384
internal const val WEIGHTED_CORE_ENTRIES: Long = 2_000_000L

// Independent components: the most groups whose outcomes are kept individually, and the slices the components take
// turns in, which grow from the initial size to the maximum.
internal const val MAX_INDIVIDUAL_OUTCOMES: Int = 64
internal const val COMPONENT_INITIAL_SLICE_NODES: Long = 64L
internal const val COMPONENT_MIN_WORK_SLICE_NODES: Long = 512L
internal const val COMPONENT_MAX_SLICE_NODES: Long = 150_000L
internal const val COMPONENT_INITIAL_SLICE_MS: Long = 250L
internal const val COMPONENT_MAX_SLICE_MS: Long = 5_000L
internal const val COMPONENT_MIN_DEADLINE_SLICE_MS: Long = 50L

// Companion searches: the work granted per millisecond.
internal const val COMPANION_WORK_PER_MS: Long = 5L
