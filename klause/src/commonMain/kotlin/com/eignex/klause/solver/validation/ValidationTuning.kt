package com.eignex.klause.solver.validation

// Every tuning constant of witness validation that is not a float margin, in one place so that each can be read
// against the others. The float margins are in `ValidationMargins.kt`.

// Visits between cancellation polls: of a source point check, of a recession check, and of finite-point
// restriction/root checks.
internal const val SOURCE_POINT_POLL_BATCH: Int = 64
internal const val RECESSION_POLL_BATCH: Int = 64
internal const val FINITE_POINT_POLL_STRIDE: Int = 2048

// Widest dyadic exponent, in bits, evaluated by repeated square roots; wider or non-dyadic exponents fall back to
// the rational-power function table.
internal const val SHORT_EXPONENT_BITS: Int = 6

// Starting series term count for transcendental source enclosure refinement; doubles until decided or caller stop.
internal const val SOURCE_ENCLOSURE_INITIAL_TERMS: Int = 16

// Starting series term count for exact logarithm witness validation; doubles until decided or caller stop.
internal const val LOGARITHM_VALIDATION_INITIAL_TERMS: Int = 18

// Starting series term count for exact circular-function witness validation; doubles until decided or caller stop.
internal const val CIRCULAR_VALIDATION_INITIAL_TERMS: Int = 16

// Starting series term count for exact rational-power logarithm comparison; doubles until decided or caller stop.
internal const val RATIONAL_POWER_INITIAL_TERMS: Int = 8

// Fixpoint passes when forward-evaluating snapped real definitions during FlatZinc decimal-publication repair;
// exceeding keeps the coordinates evaluated so far and checks published feasibility once.
internal const val PUBLISHED_REPAIR_PROPAGATION_PASSES: Int = 8

// Maximum neighbouring-double candidates checked during in-search FlatZinc decimal-publication repair; exceeding
// stops exploring neighbouring doubles and leaves the candidate unaccepted.
internal const val PUBLISHED_REPAIR_ADJACENT_PROBES: Long = 256L
