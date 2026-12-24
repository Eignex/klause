package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

/**
 * What an optimizing open-model route answers.
 *
 * [linearResult] retains exact source bounds, unattained limits and full lattice rays independently of
 * the incumbent. Rational scores use minimized units; exact nonrational values and linear evidence
 * use the original objective direction.
 */
sealed interface OpenTheoryOptimum {
    /** Source interpretation captured by a model-facing invocation, absent on an unbound value. */
    val semantics: EffectiveSourceSemantics?

    /** Statistics collected while optimizing. */
    val stats: SolveStats

    /** Checked original-source linear authority, when this invocation used the affine adapter. */
    val linearResult: LinearOptimizationResult? get() = null

    /** An assignment with a closed objective bound, or a declared-gap completion carrying [gapBound]. */
    data class Optimal(
        /** The accepted assignment. */
        val assignment: OpenTheoryAssignment,
        /** Its objective value. */
        val value: BigFraction,
        override val stats: SolveStats,
        override val linearResult: LinearOptimizationResult? = null,
        override val semantics: EffectiveSourceSemantics? = linearResult?.semantics,
        /** Proved minimized bound when completion used the declared gap; null means exact closure. */
        val gapBound: BigFraction? = null,
    ) : OpenTheoryOptimum

    /** An attained optimum whose checked value has no rational representation. */
    data class ExactOptimal(
        /** The accepted original-source assignment. */
        val assignment: OpenTheoryAssignment,
        /** Its exact objective in the original objective direction. */
        val value: SourceValue,
        override val stats: SolveStats,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : OpenTheoryOptimum

    /** The model has no feasible assignment, at any objective value. */
    data class Infeasible(
        override val stats: SolveStats,
        override val linearResult: LinearOptimizationResult? = null,
        override val semantics: EffectiveSourceSemantics? = linearResult?.semantics,
    ) : OpenTheoryOptimum

    /**
     * The model is feasible and its objective descends without limit, so it has no optimum.
     *
     * [witness] proves the model feasible and [value] is what the objective takes on it. Neither is a
     * bound: a feasible ray supplies arbitrarily low objective values while preserving source integrality.
     */
    data class Unbounded(
        /** An assignment proving the model feasible. */
        val witness: OpenTheoryAssignment,
        /** The objective value at [witness], distinct from the arbitrarily improving ray values. */
        val value: BigFraction,
        override val stats: SolveStats,
        override val linearResult: LinearOptimizationResult? = null,
        override val semantics: EffectiveSourceSemantics? = linearResult?.semantics,
    ) : OpenTheoryOptimum

    /**
     * A checked incumbent whose global optimality remains open.
     * [linearResult] may retain a separate limit or bound.
     */
    data class Bounded(
        /** Best assignment proved feasible, or null when none was. */
        val incumbent: OpenTheoryAssignment?,
        /**
         * The rational objective of [incumbent].
         * [OpenTheoryExecution.Optimize.acceptedIncumbent] also carries checked nonrational values.
         */
        val value: BigFraction?,
        /** Completion or interruption reason, separate from any typed linear claim. */
        val reason: TerminationReason,
        override val stats: SolveStats,
        override val linearResult: LinearOptimizationResult? = null,
        override val semantics: EffectiveSourceSemantics? = linearResult?.semantics,
    ) : OpenTheoryOptimum
}
