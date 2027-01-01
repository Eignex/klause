package com.eignex.klause.solver.open

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.requireMatchingSemantics
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.SolveStats

/** The common verdict surface of the complete open-model theory routes. */
sealed interface OpenTheoryResult {
    /** Effective source interpretation, or null when the producer has no source binding. */
    val semantics: EffectiveSourceSemantics?

    /** Statistics collected while deciding the model. */
    val stats: SolveStats

    /** A satisfying witness. */
    data class Sat(
        /** Satisfying assignment. */
        val assignment: OpenTheoryAssignment,
        override val stats: SolveStats,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : OpenTheoryResult

    /** A proof that the source model is infeasible. */
    data class Unsat(
        override val stats: SolveStats,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : OpenTheoryResult

    /** The search stopped before it could decide the model. */
    data class Unknown(
        /** Reason search stopped. */
        val reason: TerminationReason,
        override val stats: SolveStats,
        override val semantics: EffectiveSourceSemantics? = null,
    ) : OpenTheoryResult
}

@InternalKlauseApi
fun OpenTheoryResult.withSourceSemantics(semantics: EffectiveSourceSemantics): OpenTheoryResult {
    requireMatchingSemantics("result", this.semantics, semantics)
    if (this.semantics === semantics) return this
    return when (this) {
        is OpenTheoryResult.Sat -> copy(semantics = semantics)
        is OpenTheoryResult.Unsat -> copy(semantics = semantics)
        is OpenTheoryResult.Unknown -> copy(semantics = semantics)
    }
}

@InternalKlauseApi
fun OpenTheoryResult.withStats(stats: SolveStats): OpenTheoryResult = when (this) {
    is OpenTheoryResult.Sat -> copy(stats = stats)
    is OpenTheoryResult.Unsat -> copy(stats = stats)
    is OpenTheoryResult.Unknown -> copy(stats = stats)
}
