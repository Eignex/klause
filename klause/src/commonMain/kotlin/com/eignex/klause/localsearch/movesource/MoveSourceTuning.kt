package com.eignex.klause.localsearch.movesource

// Every tuning constant of the move sources, in one place so that each can be read against the others.

// Samples and caps of the catalog's sources; exceeding stops generating further candidates for that pick.
internal const val DEFAULT_VIOLATED_SAMPLE: Int = 4
internal const val DEFAULT_FRONTIER_CAP: Int = 32
internal const val DEFAULT_SATISFIED_SAMPLE: Int = 4
internal const val DEFAULT_ELECTED_CAP: Int = 8
internal const val DEFAULT_ARGMIN_VARS: Int = 8
internal const val DEFAULT_STALL_SWAP_CAP: Int = 16
internal const val DEFAULT_PAIR_SWAP_CAP: Int = 8

// Candidate values of an argmin jump on a wide domain; stops scanning/drawing once reached.
internal const val ARGMIN_MAX_SATISFIED_BREAKPOINTS: Int = 8
internal const val ARGMIN_FALLBACK_RANDOM_TRIES: Int = 6

// Candidate values sampled per wide integer variable during greedy initialization; wider domains draw randomly.
internal const val GREEDY_INIT_MAX_TRIES: Int = 16

// Largest geometric step seeded per leaf var during functional-objective descent; stops doubling past this step.
internal const val OBJECTIVE_SEED_MAX_STEP: Int = 4096

// Rejection-sampling attempts allowed per requested swap; stops searching for more swaps once reached.
internal const val STALL_SWAP_ATTEMPTS_PER_SWAP: Int = 4

// Partition relocations offered per call, and the attempts allowed for them; stops proposing once reached.
internal const val PARTITION_RELOCATION_PROPOSALS: Int = 4
internal const val PARTITION_RELOCATION_ATTEMPTS: Int = 24
