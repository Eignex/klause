package com.eignex.klause.result

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample

/**
 * Result of [com.eignex.klause.solver.result.satisfyUnderAssumptions]:
 * a satisfying model, a contradiction among the assumptions and the
 * hard constraints, an indeterminate stop, or a problem unsat independent of the assumptions.
 */
sealed interface SatisfyResult {
    /** Effective source interpretation, with assumption restrictions retained separately. */
    val semantics: EffectiveSourceSemantics?

    /** Satisfiable, carrying a model. */
    data class Sat(
        /** The satisfying assignment. */
        val sample: Sample,
        override val semantics: EffectiveSourceSemantics? = sample.semantics,
    ) : SatisfyResult

    /** Subset of the explicit and parameter assumptions jointly infeasible with the hard constraints.
     *  Sound but not necessarily minimal; the full input [Assumptions] when the backend extracts no sub-core. */
    data class UnsatUnderAssumptions(
        /** The assumption subset that caused infeasibility. */
        val core: Assumptions,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult

    /** Problem is unsat even with the assumptions dropped. */
    data class GloballyUnsat(
        /** The unsat core, when one is available. */
        val core: UnsatCore? = null,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult

    /** Indeterminate result (e.g. timeout). */
    data class Unknown(
        /** Why the result is indeterminate. */
        val reason: TerminationReason,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SatisfyResult
}
