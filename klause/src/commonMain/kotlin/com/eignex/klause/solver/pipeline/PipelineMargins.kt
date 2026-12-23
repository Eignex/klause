package com.eignex.klause.solver.pipeline

// Every float margin of the solve pipeline, in one place so that each can be read against the others and against the
// tolerances of the LP engine underneath.

// An LP value this close to an integer is integral to numerical joint repair and its dives.
internal const val REPAIR_INTEGRALITY_TOL: Double = 1e-6

// Distance from an integer, and from the column's bounds, that a value needs before nonlinear integer branch and bound
// splits on it.
internal const val NONLINEAR_BRANCH_TOL: Double = 1e-6

// A guarded row is violated at a point when its activity exceeds the bound by more than this share of the row's scale.
internal const val GUARDED_ROW_TOL: Double = 1e-7

// Relative slack between a local-search arm's claimed objective and the exact one when continuous terms weigh in.
internal const val OPEN_OBJECTIVE_TOLERANCE: Double = 1e-6

// Relative distance within which a binary64 ray rate reads as a fraction, and the share of the largest rate under which
// it reads as zero. Two fractions with denominators up to 1e5 lie at least 1e-10 apart, so no other fraction that small
// is this close, and the distance stays far above the few ulps that a basis solve leaves on a rate.
internal const val RAY_RATE_TOL: Double = 1e-10
