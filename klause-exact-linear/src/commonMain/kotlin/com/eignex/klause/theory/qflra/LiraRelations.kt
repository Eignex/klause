package com.eignex.klause.theory.qflra

import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.linear.ExactOrderedTerms
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.solver.search.SearchAtomPremise
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchExplanation
import com.eignex.util.numbers.BigFraction

// Structural column 0 is the strict-feasibility margin `e in [0, 1]`.
internal const val LIRA_MARGIN_COLUMN: Int = 0

internal data class DeclaredColumnBounds(
    val lower: BigFraction?,
    val upper: BigFraction?,
    val integral: Boolean,
)

internal data class NormalizedLinearRelation(
    val ordered: ExactOrderedTerms,
    val op: LinearOp,
    val rhs: BigFraction,
    val strict: Boolean,
    val allInteger: Boolean,
    val integerReduced: Boolean = false,
) {
    fun complemented(): NormalizedLinearRelation = when (op) {
        LinearOp.LE -> copy(op = LinearOp.GE, strict = !strict, integerReduced = false)
        LinearOp.GE -> copy(op = LinearOp.LE, strict = !strict, integerReduced = false)
        LinearOp.EQ -> copy(op = LinearOp.NE, strict = false, integerReduced = false)
        LinearOp.NE -> copy(op = LinearOp.EQ, strict = false, integerReduced = false)
    }
}

internal sealed interface ReducedIntegerRelation {
    data class Relation(val relation: NormalizedLinearRelation) : ReducedIntegerRelation
    data object Tautology : ReducedIntegerRelation
    data object Contradiction : ReducedIntegerRelation
}

internal data class ActiveDisequality(
    val relation: NormalizedLinearRelation,
    val premise: SearchAtomPremise,
    val level: Int,
)

internal data class EqualityKey(val ordered: ExactOrderedTerms, val rhs: BigFraction)

internal sealed interface RelaxationSolveOutcome {
    data class Conflict(
        val explanation: SearchExplanation?,
        val certified: CertifiedLpResult? = null,
    ) : RelaxationSolveOutcome

    data class Feasible(
        val primal: List<BigFraction>,
        val certified: CertifiedLpResult,
        val marginSatisfied: Boolean,
    ) : RelaxationSolveOutcome

    data class Indeterminate(val certified: CertifiedLpResult? = null) : RelaxationSolveOutcome
}

internal sealed interface LatticeReductionOutcome {
    data class Infeasible(val explanation: SearchExplanation?) : LatticeReductionOutcome
    data class FoundPoint(val point: List<BigFraction>) : LatticeReductionOutcome
    data class Split(val alternatives: List<SearchDecision>) : LatticeReductionOutcome
    data object Unavailable : LatticeReductionOutcome
}

internal sealed interface MixedRecoveryOutcome {
    data class FoundPoint(val point: List<BigFraction>) : MixedRecoveryOutcome
    data class Conflict(val explanation: SearchExplanation?) : MixedRecoveryOutcome
    data class Split(val alternatives: List<SearchDecision>) : MixedRecoveryOutcome
    data object Unavailable : MixedRecoveryOutcome
}

internal sealed interface PointVerificationResult {
    data object Valid : PointVerificationResult
    data object Invalid : PointVerificationResult
    class ViolatedDisequality(val disequality: ActiveDisequality) : PointVerificationResult
}
