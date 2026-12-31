package com.eignex.klause.result

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.evidence.SourceResultEvidence
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.stats.SolveStats

/**
 * Outcome of a single-shot `Solver.solve` call.
 *
 *  - [Sat] — the engine found a satisfying assignment.
 *  - [Unsat] — the engine proved no assignment exists. Complete backends can exhaust
 *    the search; local search can return a root-propagation refutation.
 *  - [Unknown] — the engine returned without a definitive answer (LS budget exhausted,
 *    timeout, etc.).
 */
sealed interface SolveResult {
    /** Effective source interpretation, or null for a result not bound to a source model. */
    val semantics: EffectiveSourceSemantics?

    /** Snapshot of solver-side counters for this run; [SolveStats.EMPTY] from backends that record none. */
    val stats: SolveStats

    /** Optional original-source claims and derivations; null when capture was not requested. */
    val evidence: SourceResultEvidence?

    /** Satisfiable, carrying a model. */
    data class Sat(
        /** The satisfying assignment. */
        val assignment: Sample,
        override val stats: SolveStats = SolveStats.EMPTY,
        override val evidence: SourceResultEvidence? = null,
        override val semantics: EffectiveSourceSemantics? = assignment.semantics,
    ) : SolveResult

    /**
     * Proven infeasible. [core] is an optional jointly-unsat subset of factor ids, `null` from
     * backends that do not compute one.
     */
    data class Unsat(
        val core: UnsatCore? = null,
        override val stats: SolveStats = SolveStats.EMPTY,
        /**
         * A jointly refuted, not necessarily minimal, subset of `params.assumptions`, or `null` when the
         * backend computes none.
         */
        val assumptionCore: Assumptions? = null,
        override val evidence: SourceResultEvidence? = null,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SolveResult

    /** Indeterminate (e.g. timeout or budget exhaustion). */
    data class Unknown(
        /** Why the result is indeterminate (e.g. timeout). */
        val reason: TerminationReason,
        override val stats: SolveStats = SolveStats.EMPTY,
        override val evidence: SourceResultEvidence? = null,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : SolveResult
}

@InternalKlauseApi
fun SolveResult.withStats(stats: SolveStats): SolveResult = when (this) {
    is SolveResult.Sat -> copy(stats = stats)
    is SolveResult.Unsat -> copy(stats = stats)
    is SolveResult.Unknown -> copy(stats = stats)
}
