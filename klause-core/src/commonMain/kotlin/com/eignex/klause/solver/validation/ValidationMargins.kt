package com.eignex.klause.solver.validation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.util.numeric.MeasuredReal
import com.eignex.util.numbers.BigFraction

// Every float margin of witness validation, in one place so that each can be read against the others.

// Default working feasibility tolerance, matching the numerical source default feasibility slack (1e-7). Exact-mode
// solves use this default for floating-point guidance and certify every claim in exact arithmetic.
@InternalKlauseApi
const val DEFAULT_WORKING_FEASIBILITY_TOLERANCE: Double = 1e-7

// Bounds within which a solve's source feasibility tolerance drives binary64 working tolerances: below 1e-9 basis
// update drift prevents convergence; above 1e-4 pivot zeroing and 10x integrality noise grow unsafe.
@InternalKlauseApi
const val MIN_WORKING_FEASIBILITY_TOLERANCE: Double = 1e-9

@InternalKlauseApi
const val MAX_WORKING_FEASIBILITY_TOLERANCE: Double = 1e-4

// Maps a solve's source feasibility tolerance to a working binary64 feasibility tolerance.
@InternalKlauseApi
fun workingFeasibilityToleranceFor(sourceTolerance: Double): Double =
    if (sourceTolerance.isFinite() && sourceTolerance > 0.0) {
        sourceTolerance.coerceIn(MIN_WORKING_FEASIBILITY_TOLERANCE, MAX_WORKING_FEASIBILITY_TOLERANCE)
    } else {
        DEFAULT_WORKING_FEASIBILITY_TOLERANCE
    }

// Translates a source's effective feasibility policy into its working binary64 feasibility tolerance.
@InternalKlauseApi
fun SourceTolerance?.workingFeasibilityTolerance(): Double {
    val policy = this ?: return DEFAULT_WORKING_FEASIBILITY_TOLERANCE
    if (policy.isExact) return DEFAULT_WORKING_FEASIBILITY_TOLERANCE
    return workingFeasibilityToleranceFor(policy.leadingSlack())
}

// Relative slack between an arm's claimed objective and the one re-evaluated from its assignment: 10x the working
// feasibility tolerance (1e-6 at the default 1e-7), tolerating binary64 summation drift across workers. Exceeding
// rejects the candidate witness.
@InternalKlauseApi
fun objectiveClaimTolerance(feasibilityTolerance: Double): Double = 10.0 * feasibilityTolerance

// Relative error up to which an exact-evaluated objective is reported as a binary64 number (9 significant digits,
// well inside the default 1e-7 feasibility tolerance and far above binary64 rounding). Exceeding declines the
// numerical witness as unreportable.
@InternalKlauseApi
const val MAX_OBJECTIVE_ERROR: Double = 1e-9

// Margin a strict real row keeps from its bound under a positive tolerance (10x the default 1e-7 tolerance),
// and the share of it (1/10) that caps the slack the row is granted beyond that margin so binary64 rounding
// cannot turn a strict inequality into a non-strict one.
internal val STRICT_REAL_MARGIN: BigFraction = BigFraction.of(1L, 1_000_000L)

@InternalKlauseApi
val STRICT_MARGIN_SLACK_FRACTION: BigFraction = BigFraction.of(1L, 10L)
internal val STRICT_MARGIN_SLACK_SHARE: MeasuredReal = MeasuredReal.of(STRICT_MARGIN_SLACK_FRACTION)
