package com.eignex.klause.formats.opb

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.model.PbOp
import com.eignex.klause.solver.pipeline.DeferredSource
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigInt

/** Parsed OPB/WBO statements before budgeted preparation lowers them to a solver model. */
data class OpbDocument(
    /** Number of declared Boolean variables. */
    val numDeclaredVars: Int,
    /** Statements in source order. */
    val statements: List<OpbStatement>,
    /** Effective interpretation captured during parsing. */
    override val semantics: EffectiveSourceSemantics = opbSemantics.resolve(),
) : DeferredSource {
    /** Whether the document declares an explicit `min:` objective, a WBO `soft:` header or any soft constraint. */
    val hasObjective: Boolean = statements.any {
        it is OpbStatement.Objective || it is OpbStatement.SoftHeader ||
            (it is OpbStatement.Constraint && it.softCost != null)
    }

    override val embeddedObjectiveSense: ObjectiveSense?
        get() = if (hasObjective) ObjectiveSense.MINIMIZE else null

    override fun prepare(
        settings: ProblemSettings,
        cancellation: ExecutionControl,
        boundCancellation: ExecutionControl,
    ): DeferredSourceOutcome = OpbDecoder.prepare(this, settings, cancellation)
}

/** One parsed OPB statement. */
sealed interface OpbStatement {
    /** A minimisation objective. */
    data class Objective(
        /** Objective terms. */
        val terms: List<OpbTerm>,
    ) : OpbStatement

    /** A WBO soft-constraint header. */
    data class SoftHeader(
        /** Optional top cost. */
        val top: Long?,
    ) : OpbStatement

    /** A hard or soft pseudo-Boolean relation. */
    data class Constraint(
        /** Optional cost of violating the relation. */
        val softCost: Long?,
        /** Pseudo-Boolean relation. */
        val relation: OpbRelation,
    ) : OpbStatement
}

/** A coefficient multiplied by a conjunction of literals. */
data class OpbTerm(
    /** Integer coefficient. */
    val coefficient: BigInt,
    /** Conjoined literals in `Lit` encoding over zero-based variable ids. */
    val literals: IntArray,
)

/** A pseudo-Boolean relation from an OPB source document. */
data class OpbRelation(
    /** Left-hand-side terms. */
    val terms: List<OpbTerm>,
    /** Relation operator. */
    val op: PbOp,
    /** Right-hand-side bound. */
    val bound: BigInt,
)
