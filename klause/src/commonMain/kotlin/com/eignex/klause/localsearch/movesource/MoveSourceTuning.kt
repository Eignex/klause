package com.eignex.klause.localsearch.movesource

// Every tuning constant of the move sources, in one place so that each can be read against the others.

// Samples and caps of the catalog's sources.
internal const val DEFAULT_VIOLATED_SAMPLE: Int = 4
internal const val DEFAULT_FRONTIER_CAP: Int = 32
internal const val DEFAULT_SATISFIED_SAMPLE: Int = 4
internal const val DEFAULT_ELECTED_CAP: Int = 8
internal const val DEFAULT_ARGMIN_VARS: Int = 8
internal const val DEFAULT_STALL_SWAP_CAP: Int = 16
internal const val DEFAULT_PAIR_SWAP_CAP: Int = 8

// Candidate values of an argmin jump on a wide domain.
internal const val ARGMIN_MAX_SATISFIED_BREAKPOINTS: Int = 8
internal const val ARGMIN_FALLBACK_RANDOM_TRIES: Int = 6

// Largest geometric step seeded per leaf var during functional-objective descent.
internal const val OBJECTIVE_SEED_MAX_STEP: Int = 4096

// Rejection-sampling attempts allowed per requested swap.
internal const val STALL_SWAP_ATTEMPTS_PER_SWAP: Int = 4

// Partition relocations offered per call, and the attempts allowed for them.
internal const val PARTITION_RELOCATION_PROPOSALS: Int = 4
internal const val PARTITION_RELOCATION_ATTEMPTS: Int = 24
