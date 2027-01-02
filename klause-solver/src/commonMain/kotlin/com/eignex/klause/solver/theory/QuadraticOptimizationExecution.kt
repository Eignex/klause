package com.eignex.klause.solver.theory

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solver.result.QuadraticOptimizationResult

/** Exact quadratic source result and arithmetic diagnostics for one invocation. */
data class QuadraticOptimizationExecution(
    /** Incumbent, global proof or explicit incomplete result. */
    val result: QuadraticOptimizationResult,
    /** Polynomial work, projection and lifting counters. */
    val polynomialStats: PolynomialTheoryStats,
    /** Numerical proposal and certification work. */
    val numericalWork: Long,
    /** Cumulative native arithmetic work. */
    val nativeWork: Long,
    /** Mandatory arithmetic representation decline, when one stopped execution. */
    val resource: PolynomialTheoryResource? = null,
    /** Source interpretation captured for this invocation, absent on an unbound execution. */
    val semantics: EffectiveSourceSemantics? = null,
) {
    private var retainedPublication: QuadraticIncumbentPublication? = null

    /**
     * Latest accepted source publication. Render this incumbent before the terminal marker when present;
     * a limit or ray certificate can retain a different private witness that is not a new improvement.
     */
    val acceptedIncumbent: QuadraticIncumbentPublication? get() = retainedPublication

    @InternalKlauseApi
    fun retainPublication(publication: QuadraticIncumbentPublication?) {
        retainedPublication = publication
    }
}
