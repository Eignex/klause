package com.eignex.klause.lp.cut

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.TABLEAU_CUT_MAX_COEFF
import com.eignex.klause.lp.engine.TABLEAU_CUT_MAX_DYNAMISM
import com.eignex.klause.lp.engine.TABLEAU_CUT_MIN_COEFF
import com.eignex.klause.lp.engine.lpIntegralityTolerance

// Every float margin of cut separation and the cut pool, in one place so that each can be read against the
// others and against the tolerances of the LP engine that produced the point.

// A candidate cut counts as violated only when the LP point misses it by more than 10x the LP's primal
// feasibility tolerance, so a cut is never added for a violation inside the LP's own error.
@InternalKlauseApi
fun cutViolationTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// A pooled cut is active when its slack at the LP point lies within 10x the LP's primal feasibility tolerance.
@InternalKlauseApi
fun cutActiveTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    10.0 * feasibilityTolerance

// Flow on an arc of the circuit support graph below which the arc is absent (and above 1 minus it, saturated):
// follows the LP engine's integrality tolerance.
@InternalKlauseApi
fun circuitFlowTolerance(feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE): Double =
    lpIntegralityTolerance(feasibilityTolerance)

// Minimum distance, in units of the cut's norm, by which a cut must separate the LP point to be kept:
// fixed-node MIP and GeneralizedMKP A/B (1e-4..1e-2) showed 1e-3 improves early GeneralizedMKP incumbents
// while preserving 36k/MIP bounds and reducing LP work on blend2, beavma, f2gap40400, and mknapcb1-2,
// whereas 1e-2 degrades blend2 and f2gap40400.
@InternalKlauseApi
const val DEFAULT_MIN_CUT_EFFICACY: Double = 1e-3

// Effective cut efficacy floor: never below the LP's own cut-violation noise.
@InternalKlauseApi
fun minCutEfficacy(
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    minEfficacy: Double = DEFAULT_MIN_CUT_EFFICACY,
): Double = maxOf(minEfficacy, cutViolationTolerance(feasibilityTolerance))

// Root cut rounds stop when the bound gains no more than this share of its scale: fixed-node MIP A/B
// (1e-6..1e-4, 3 seeds) lost objective quality on 6/42 cases at 1e-4 and tied at 1e-6 with slightly higher time.
@InternalKlauseApi
const val DEFAULT_CUT_TAILING_OFF_RELATIVE: Double = 1e-5

// Coefficient range of a numerical model cut: the smallest and largest magnitude and their largest ratio, the same
// range `NumericalCutRow` holds every finished cut to.
@InternalKlauseApi
const val MODEL_CUT_MIN_COEFF: Double = TABLEAU_CUT_MIN_COEFF

@InternalKlauseApi
const val MODEL_CUT_MAX_COEFF: Double = TABLEAU_CUT_MAX_COEFF

@InternalKlauseApi
const val MODEL_CUT_MAX_DYNAMISM: Double = TABLEAU_CUT_MAX_DYNAMISM

// Numerical c-MIR pivot divisor floor and RHS fractionality margin: pivots or fractional parts inside these margins
// are skipped to avoid ill-conditioned division.
@InternalKlauseApi
const val MODEL_CUT_MIN_DIVISOR: Double = 1e-9

@InternalKlauseApi
const val DEFAULT_MODEL_CUT_MIN_FRACTIONAL_PART: Double = 1e-4

// Bounds on the positive row-aggregation multiplier `λ = |a₁/a₂|` when canceling a shared continuous variable in
// 2-row c-MIR: keeps combined row dynamism within binary64 conditioning limits (1e4^2 = 1e8 == MODEL_CUT_MAX_DYNAMISM).
@InternalKlauseApi
const val MODEL_CUT_MIN_AGG_MULTIPLIER: Double = 1e-4

@InternalKlauseApi
const val MODEL_CUT_MAX_AGG_MULTIPLIER: Double = 1e4

// Minimum normalized gap required to emit a scheduling completion cut; smaller gaps are not separated.
@InternalKlauseApi
const val DEFAULT_SCHEDULING_COMPLETION_MIN_GAP: Double = 1e-6
