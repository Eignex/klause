package com.eignex.klause.formats.dimacs

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl

/** A parsed DIMACS CNF document before budgeted preparation lowers it to a solver problem. */
data class CnfDocument(
    /** Number of declared Boolean variables. */
    val numBoolVars: Int,
    /** Clauses as klause-encoded literals (0-based variables). */
    val clauses: List<IntArray>,
    /** Whether the source contained an empty clause. */
    val triviallyUnsat: Boolean,
    /** Effective interpretation captured during parsing. */
    override val semantics: EffectiveSourceSemantics = dimacsSemantics.resolve(),
) : DeferredSource {
    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome = lowerDimacsDocument(
        numBoolVars, clauses, triviallyUnsat, semantics, settings, cancellation,
    )
}

/** A weighted DIMACS clause. */
data class WeightedCnfClause(
    /** Penalty when this clause is false. */
    val weight: Long,
    /** Clause literals. */
    val literals: IntArray,
)

/** A parsed WCNF document before budgeted preparation builds hard clauses and weighted objectives. */
data class WcnfDocument(
    /** Number of original Boolean variables. */
    val numOriginalBoolVars: Int,
    /** Hard clauses in raw literal order. */
    val hardClauses: List<IntArray>,
    /** Soft clauses in raw literal order. */
    val softClauses: List<WeightedCnfClause>,
    /** Whether a hard empty clause occurred. */
    val triviallyUnsat: Boolean,
    /** Cost from soft empty clauses. */
    val fixedCost: Long,
    /** Effective interpretation captured during parsing. */
    override val semantics: EffectiveSourceSemantics = wcnfSemantics.resolve(),
) : DeferredSource {
    override val embeddedObjectiveSense: ObjectiveSense get() = ObjectiveSense.MINIMIZE

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome = lowerDimacsDocument(
        numOriginalBoolVars, hardClauses, triviallyUnsat, semantics, settings, cancellation, softClauses, fixedCost,
    )
}
