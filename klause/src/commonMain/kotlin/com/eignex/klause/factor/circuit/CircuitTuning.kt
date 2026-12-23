package com.eignex.klause.factor.circuit

// Every tuning constant of the circuit factors, in one place so that each can be read against the others.

// Widest successor domain that a repair enumerates, and the draws it takes from a wider one.
internal const val CIRCUIT_REPAIR_TARGETS: Int = 4

// Moves offered per proposal, and the attempts allowed for each of them.
internal const val CIRCUIT_MAX_SWAP_CANDIDATES: Int = 4
internal const val CIRCUIT_MOVE_ATTEMPT_STRIDE: Int = 6
internal const val SUBCIRCUIT_STRUCTURED_MOVE_CAP: Int = 4
internal const val SUBCIRCUIT_MOVE_ATTEMPT_STRIDE: Int = 8

// Keeps a reversal a cheap local move rather than a near-global rewrite.
internal const val CIRCUIT_MAX_REVERSAL_SEGMENT: Int = 12

// Completion of a fixed tour: the work of its propagation and of its conditioning, the widest selector domain
// that is probed, and the probes of one completion.
internal const val FIXED_TOUR_PROPAGATION_WORK: Long = 500_000L
internal const val FIXED_TOUR_CONDITIONING_WORK: Long = 65_536L
internal const val FIXED_TOUR_SELECTOR_VALUES: Long = 16L
internal const val FIXED_TOUR_SELECTOR_PROBES: Int = 96
