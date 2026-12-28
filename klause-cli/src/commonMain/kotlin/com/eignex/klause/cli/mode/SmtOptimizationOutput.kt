package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.arithmeticObjectiveText
import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.formats.smtlib.smtAlgebraicTerm
import com.eignex.klause.formats.smtlib.smtSymbolicTerm
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult

internal fun smtStatus(verdict: Verdict): String = when (verdict) {
    Verdict.UNSATISFIABLE -> "unsat"
    Verdict.UNKNOWN -> "unknown"
    else -> "sat"
}

internal fun smtObjective(objective: SourceValue): String = when (objective) {
    is SourceValue.Algebraic -> smtAlgebraicTerm(objective.value)
    is SourceValue.Symbolic -> smtSymbolicTerm(objective.value)
    else -> arithmeticObjectiveText(objective)
}

internal class SmtOptimizationOutput(private val comment: (String) -> Unit) {
    private var linearLimit: String? = null
    private var quadraticLimit: String? = null

    fun reset() {
        linearLimit = null
        quadraticLimit = null
    }

    fun quadratic(result: QuadraticOptimizationResult, witnessed: Boolean) {
        quadraticLimit = if (result is QuadraticOptimizationResult.UnattainedLimit) limit(result.sense) else null
        if (witnessed && result is QuadraticOptimizationResult.WithIncumbent) {
            comment("objective=${smtAlgebraicTerm(result.incumbent.value)}")
        }
        val bound = when (result) {
            is QuadraticOptimizationResult.Optimal -> result.bound
            is QuadraticOptimizationResult.UnattainedLimit -> result.bound
            is QuadraticOptimizationResult.BestFound -> result.bound
            is QuadraticOptimizationResult.Unknown -> result.bound
            else -> null
        }
        bound?.let { emitBound(result.sense, smtAlgebraicTerm(it.value), it.strict) }
    }

    fun linear(result: LinearOptimizationResult) {
        val sense = result.scope.objective?.sense
        val claim = result.terminal?.claim
        linearLimit = if (claim is SourceClaim.Limit) limit(sense) else null
        val bound = when (claim) {
            is SourceClaim.Optimal -> SourceClaim.Bound(claim.value)
            is SourceClaim.Limit -> SourceClaim.Bound(claim.value, strict = true)
            else -> result.bound?.claim as? SourceClaim.Bound
        } ?: return
        emitBound(sense, smtObjective(bound.value), bound.strict)
    }

    fun completion(verdict: Verdict): String {
        val status = linearLimit ?: quadraticLimit ?: verdict.name.lowercase().replace('_', '-')
        return "optimizationStatus=$status"
    }

    private fun limit(sense: ObjectiveSense?): String =
        if (sense == ObjectiveSense.MINIMIZE) "unattained-infimum" else "unattained-supremum"

    private fun emitBound(sense: ObjectiveSense?, value: String, strict: Boolean) {
        val direction = if (sense == ObjectiveSense.MINIMIZE) "lower" else "upper"
        comment("objectiveBoundDirection=$direction")
        comment("objectiveBound=$value")
        comment("objectiveBoundStrict=$strict")
    }
}
