package com.eignex.klause.solver.execution

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult

/**
 * What a source execution established, in one vocabulary for every route.
 *
 * Every objective value and bound is in the original source's direction and units, whatever scale or sense the
 * producing engine worked in. A maximized source therefore has its optimum as written and a bound above it.
 */
sealed interface SourceAnswer {
    /** The source was prepared or its execution plan inspected, and no engine ran. */
    data object Prepared : SourceAnswer

    /** A feasible point, with no objective value stated. */
    data class Satisfied(
        /** The feasible source point. */
        val point: OpenTheoryAssignment,
        /** Proved bound on every feasible objective value, when the source has an objective and one is known. */
        val bound: SourceBound? = null,
    ) : SourceAnswer

    /** The source has no feasible point. */
    data object Infeasible : SourceAnswer

    /** An attained optimum, or a point proved to lie within the declared optimality gap of one. */
    data class Optimal(
        /** The optimal source point. */
        val point: OpenTheoryAssignment,
        /** The proved optimal value, which [point] attains, or within a declared gap the value of [point] itself. */
        val value: SourceValue,
        /** Proved bound that closed the declared gap, or null for an exact optimum, whose bound is [value]. */
        val gapBound: SourceBound? = null,
    ) : SourceAnswer

    /** A finite objective limit that no feasible point attains. */
    data class Limit(
        /** A feasible source point short of the limit. */
        val point: OpenTheoryAssignment,
        /** Objective value of [point]. */
        val value: SourceValue,
        /** The unattained limit. */
        val bound: SourceBound,
    ) : SourceAnswer

    /** The objective improves without limit. */
    data class Unbounded(
        /** A feasible source point from which the objective improves. */
        val point: OpenTheoryAssignment,
        /** Objective value of [point], which bounds nothing. */
        val value: SourceValue,
    ) : SourceAnswer

    /** The best feasible point of an unfinished optimization. */
    data class Incumbent(
        /** The best source point found. */
        val point: OpenTheoryAssignment,
        /** Objective value of [point]. */
        val value: SourceValue,
        /** Proved bound on every feasible objective value, when one is known. */
        val bound: SourceBound? = null,
    ) : SourceAnswer

    /**
     * The best point by a caller's own score. The score is the caller's function rather than a source objective, so
     * it has no exact source value here. The finite result keeps it for the strategy call that supplied the function.
     */
    data class Scored(
        /** The best source point found. */
        val point: OpenTheoryAssignment,
        /** Whether no feasible point scores better, within the declared optimality gap. */
        val optimal: Boolean,
    ) : SourceAnswer

    /** Neither a feasible point nor a completed proof. */
    data class Undecided(
        /** Proved bound on every feasible objective value, when one is known. */
        val bound: SourceBound? = null,
    ) : SourceAnswer
}

/** A proved objective bound: a lower bound of a minimized source and an upper bound of a maximized one. */
data class SourceBound(
    /** The bound in the original source's direction and units. */
    val value: SourceValue,
    /** Whether every feasible objective value lies strictly beyond [value]. */
    val strict: Boolean,
)

// The point the answer rests on, if it holds one.
internal val SourceAnswer.point: OpenTheoryAssignment? get() = when (this) {
    is SourceAnswer.Satisfied -> point
    is SourceAnswer.Optimal -> point
    is SourceAnswer.Limit -> point
    is SourceAnswer.Unbounded -> point
    is SourceAnswer.Incumbent -> point
    is SourceAnswer.Scored -> point
    SourceAnswer.Prepared, SourceAnswer.Infeasible, is SourceAnswer.Undecided -> null
}

internal fun OpenTheoryResult.sourceAnswer(): SourceAnswer = when (this) {
    is OpenTheoryResult.Sat -> SourceAnswer.Satisfied(assignment)
    is OpenTheoryResult.Unsat -> SourceAnswer.Infeasible
    is OpenTheoryResult.Unknown -> SourceAnswer.Undecided()
}

// [reason] restates why an undecided run stopped, and is read only for one.
internal inline fun SolveResult.openResult(
    assignment: (Sample) -> OpenTheoryAssignment = { OpenTheoryAssignment.Sampled(it) },
    reason: (TerminationReason) -> TerminationReason = { it },
): OpenTheoryResult = when (this) {
    is SolveResult.Sat -> OpenTheoryResult.Sat(assignment(this.assignment), stats)
    is SolveResult.Unsat -> OpenTheoryResult.Unsat(stats)
    is SolveResult.Unknown -> OpenTheoryResult.Unknown(reason(this.reason), stats)
}
