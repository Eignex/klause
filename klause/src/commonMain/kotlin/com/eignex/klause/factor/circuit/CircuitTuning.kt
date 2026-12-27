package com.eignex.klause.factor.circuit

// Every tuning constant of the circuit factors, in one place so that each can be read against the others.

// Widest successor domain that a repair enumerates; wider domains draw this many random targets instead.
internal const val CIRCUIT_REPAIR_TARGETS: Int = 4

// Moves offered per proposal, and the attempts allowed for each of them; proposal generation stops once reached.
internal const val CIRCUIT_MAX_SWAP_CANDIDATES: Int = 4
internal const val CIRCUIT_MOVE_ATTEMPT_STRIDE: Int = 6
internal const val SUBCIRCUIT_STRUCTURED_MOVE_CAP: Int = 4
internal const val SUBCIRCUIT_MOVE_ATTEMPT_STRIDE: Int = 8

// Widest reversed segment for 2-opt tour moves; follows CIRCUIT_MAX_SWAP_CANDIDATES * 2 so compound probes touch at
// most 9 arcs regardless of tour length. Longer reversals are omitted while shorter 2-opt, Or-opt, and swaps cover
// the tour.
internal const val CIRCUIT_TWO_OPT_MAX_SEGMENT: Int = CIRCUIT_MAX_SWAP_CANDIDATES * 2

// Randomized greedy tour-seeding attempts before declining seedFeasible; follows CIRCUIT_MAX_SWAP_CANDIDATES * 2.
// Exceeding it declines seeding and leaves the constraint to ordinary repair.
internal const val CIRCUIT_SEED_ATTEMPTS: Int = CIRCUIT_MAX_SWAP_CANDIDATES * 2
