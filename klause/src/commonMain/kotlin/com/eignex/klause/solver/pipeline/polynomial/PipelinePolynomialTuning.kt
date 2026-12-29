package com.eignex.klause.solver.pipeline.polynomial

// Tuning constants for the exact polynomial pipeline's real-column local search completion.

// Maximum denominator for continued-fraction rational snapping when testing a polished floating-point candidate
// against exact `QfNra`; keeps rational point probes compact while recovering simple exact fractions before
// widening to an isolating box.
internal const val QFNRA_LS_SNAP_MAX_DENOMINATOR: Long = 1_000L

// Denominator of the isolating rational half-width (`1 / QFNRA_LS_BOX_DENOMINATOR`) around a polished real
// candidate when exact point snapping does not certify a witness (such as irrational algebraic roots), letting
// `QfNra` isolate roots inside a narrow box without forcing a global decomposition; a refuted or undecided box
// yields control so local search restarts in another basin.
internal const val QFNRA_LS_BOX_DENOMINATOR: Long = 100L

// Initial polynomial arithmetic work allowance for a single isolating-box `QfNra` probe when snapped point
// certification fails. Doubles after each budget-capped box probe so early runaway projections yield quickly to
// another local-search basin while harder isolating boxes stay reachable as solve work accumulates.
internal const val QFNRA_LS_BOX_WORK_INITIAL: Long = 50_000L
