package com.eignex.klause.solver.pipeline.finite

import kotlin.time.Duration
import kotlin.time.Duration.Companion.milliseconds

// Every tuning constant of the finite route, in one place so that each can be read against the others.

// Models above any of these caps keep the default portfolio scenario without auto-enabling early weighted-core
// admission.
internal const val WEIGHTED_CORE_COLUMNS: Int = 16_384
internal const val WEIGHTED_CORE_FACTORS: Int = 16_384
internal const val WEIGHTED_CORE_ENTRIES: Long = 2_000_000L

// Independent components: above MAX_INDIVIDUAL_OUTCOMES telemetry records one batch outcome string; above
// COMPONENT_COMPACTION_MIN_GROUPS active blocks, tiny discrete blocks with at most COMPONENT_TINY_MAX_FACTORS
// factors are merged into one batch to avoid per-component startup overhead; slice caps bound one round-robin
// turn per component, pausing unfinished components and doubling their slice up to the maximum.
internal const val MAX_INDIVIDUAL_OUTCOMES: Int = 64
internal const val COMPONENT_COMPACTION_MIN_GROUPS: Int = 8
internal const val COMPONENT_TINY_MAX_FACTORS: Int = 4
internal const val COMPONENT_INITIAL_SLICE_NODES: Long = 64L
internal const val COMPONENT_MIN_WORK_SLICE_NODES: Long = 512L
internal const val COMPONENT_MAX_SLICE_NODES: Long = 150_000L
internal const val COMPONENT_INITIAL_SLICE_MS: Long = 250L
internal const val COMPONENT_MAX_SLICE_MS: Long = 5_000L
internal const val COMPONENT_MIN_DEADLINE_SLICE_MS: Long = 50L

// Companion searches: work granted per millisecond in reproducible mode and default active/slice durations.
// Exceeding the active limit permanently retires that companion arm while complete portfolio arms continue;
// exceeding a slice limit pauses and resumes on the next slice.
internal const val COMPANION_WORK_PER_MS: Long = 5L
internal val COMPANION_DEFAULT_ACTIVE_LIMIT: Duration = 4_000.milliseconds
internal val COMPANION_DEFAULT_SLICE_LIMIT: Duration = 250.milliseconds

// Finite numerical traversal companion eligibility: models above column or factor caps decline construction; slice
// millis caps one traversal turn before pausing.
internal const val FINITE_NUMERICAL_COMPANION_SLICE_MS: Long = 1_000L
internal const val FINITE_NUMERICAL_COMPANION_MAX_COLUMNS: Long = 4_096L
internal const val FINITE_NUMERICAL_COMPANION_MAX_FACTORS: Int = 16_384
