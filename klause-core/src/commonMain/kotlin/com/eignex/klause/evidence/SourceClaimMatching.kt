package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
fun sameSourceClaimKind(first: SourceClaim, second: SourceClaim): Boolean = when (first) {
    is SourceClaim.Witness -> second is SourceClaim.Witness
    is SourceClaim.Bound -> second is SourceClaim.Bound
    is SourceClaim.Optimal -> second is SourceClaim.Optimal
    is SourceClaim.Limit -> second is SourceClaim.Limit
    is SourceClaim.Unbounded -> second is SourceClaim.Unbounded
    is SourceClaim.Ray -> second is SourceClaim.Ray
    is SourceClaim.Consequence -> second is SourceClaim.Consequence
    SourceClaim.Refutation -> second == SourceClaim.Refutation
}

@InternalKlauseApi
fun matchSourceClaims(
    first: SourceClaim, second: SourceClaim, cancellation: ExecutionControl,
): SourceEvidenceCheck = try {
    evidenceCheck(cancellation, "source claim") { evaluator ->
        val matches = when (first) {
            is SourceClaim.Witness -> second is SourceClaim.Witness &&
                matchSample(first.sample, second.sample, evaluator)
            is SourceClaim.Bound -> second is SourceClaim.Bound && first.strict == second.strict &&
                matchValue(first.value, second.value, evaluator)
            is SourceClaim.Optimal -> second is SourceClaim.Optimal &&
                matchSample(first.sample, second.sample, evaluator) &&
                matchValue(first.value, second.value, evaluator)
            is SourceClaim.Limit -> second is SourceClaim.Limit &&
                matchSample(first.sample, second.sample, evaluator) &&
                matchValue(first.value, second.value, evaluator)
            is SourceClaim.Unbounded -> second is SourceClaim.Unbounded &&
                matchSample(first.sample, second.sample, evaluator)
            is SourceClaim.Ray -> second is SourceClaim.Ray && first.direction == second.direction &&
                matchSample(first.sample, second.sample, evaluator)
            is SourceClaim.Consequence -> second is SourceClaim.Consequence && first.inequality == second.inequality
            SourceClaim.Refutation -> second == SourceClaim.Refutation
        }
        if (matches) SourceEvidenceCheck.Checked
        else SourceEvidenceCheck.Rejected("captured evidence does not match the actual source claim")
    }
} catch (stop: ClaimUnavailable) {
    SourceEvidenceCheck.Unavailable(stop.reason)
}

private fun matchValue(first: SourceValue, second: SourceValue, evaluator: ExactScalarEvaluator): Boolean {
    if (first is SourceValue.Extension || second is SourceValue.Extension) return first === second
    val left = ExactScalar.of(first) ?: error("symbolic values require their source checker")
    val right = ExactScalar.of(second) ?: error("symbolic values require their source checker")
    val comparison = evaluator.compare(left, right) ?: throw ClaimUnavailable(ALGEBRAIC_UNAVAILABLE)
    return comparison == 0
}

private fun matchSample(first: Sample, second: Sample, evaluator: ExactScalarEvaluator): Boolean {
    if (first.numBoolVars != second.numBoolVars || first.numIntVars != second.numIntVars ||
        first.numRealVars != second.numRealVars
    ) return false
    for (id in 0 until first.numBoolVars) {
        evaluator.step()
        if (first.boolValue(id) != second.boolValue(id)) return false
    }
    for (id in 0 until first.numIntVars) {
        evaluator.step()
        if (first.exactIntValue(id) != second.exactIntValue(id)) return false
    }
    for (id in 0 until first.numRealVars) {
        val left = first.algebraicReals?.get(id)?.let { SourceValue.Algebraic(it) }
            ?: first.exactReals?.get(id)?.let { SourceValue.Rational(it) }
            ?: throw ClaimUnavailable("source claim lacks exact real coordinates")
        val right = second.algebraicReals?.get(id)?.let { SourceValue.Algebraic(it) }
            ?: second.exactReals?.get(id)?.let { SourceValue.Rational(it) }
            ?: throw ClaimUnavailable("source claim lacks exact real coordinates")
        if (!matchValue(left, right, evaluator)) return false
    }
    return true
}

private class ClaimUnavailable(val reason: String) : RuntimeException()
