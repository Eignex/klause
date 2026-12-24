package com.eignex.klause.solver.execution

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.util.numbers.BigFraction

/** Conclusion about the original source under its captured tolerance policy. */
enum class LinearSourceConclusion {
    /** No accepted source conclusion is available. */
    UNKNOWN,

    /** An original-source point is accepted. */
    SATISFIABLE,

    /** An accepted source point is optimal, as proved exactly or declared by a numerical solve. */
    OPTIMAL,

    /** The source is infeasible, as proved exactly or declared by a numerical solve. */
    UNSATISFIABLE,

    /** A checked source trajectory improves the original objective without limit. */
    UNBOUNDED,

    /** A checked original-source objective limit is unattained. */
    LIMIT,
}

/** Immutable original-unit result beside the complete retained native result. */
class LinearSourceOutcome internal constructor(
    /** Affine portion of the original source snapshot. */
    val source: LinearSourceProblem,
    /** Accepted original declaration coordinates and objective, if one was checked. */
    val incumbent: LinearSourceWitness?,
    /** Native conclusion in its own retained model scope. */
    val nativeConclusion: LinearSourceConclusion,
    /** Conclusion about the original source. */
    val conclusion: LinearSourceConclusion,
    /** Whether the native view retains the nominal rational source exactly. */
    val nominalSourceExact: Boolean,
    /** Whether nominal constraints retain source feasibility independently of objective projection. */
    val nominalConstraintsExact: Boolean,
    /** Whether the native terminal covers the whole nominal source rather than supplied conditions. */
    val nativeClaimsUnrestricted: Boolean,
    /** Positive multiplier from original objective units to the retained working objective. */
    val objectiveScale: BigFraction,
    /** Native global bound with its model scope; independent proof validation is separate. */
    val nativeObjectiveBound: LinearSourceBound? = null,
    /**
     * Proved original-unit objective bound of an [LinearSourceConclusion.OPTIMAL] [incumbent] that lies within the
     * source optimality gap of it, a lower bound when minimizing and an upper bound when maximizing; null for an
     * exact optimum or another conclusion.
     */
    val gapBound: BigFraction? = null,
    /**
     * Proved original-unit bound of a native optimum that holds only within the optimality gap, in the source
     * direction, whether or not the source outcome confirms it; null for an exact native optimum or none.
     */
    val nativeGapBound: BigFraction? = null,
    /** Captured quadratic source, when the result belongs to one. */
    val quadraticSource: QuadraticSourceProblem? = null,
) {
    /** Whether terminal statuses rest on numerical deductions rather than exact ones. */
    val numericalClaims: Boolean get() = source.semantics.effective.feasibilityTolerance?.isExact == false
}
