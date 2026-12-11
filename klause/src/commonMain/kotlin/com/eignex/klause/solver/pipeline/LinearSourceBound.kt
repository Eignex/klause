package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.util.numbers.BigFraction

/** Native global bound in original objective units, with its accepted-set coverage. */
class LinearSourceBound internal constructor(
    /** Original-unit objective bound. */
    val value: BigFraction,
    /** Minimization supplies a lower bound; maximization supplies an upper bound. */
    val sense: ObjectiveSense,
    /** Whether every feasible objective in the bound's model scope lies strictly beyond [value]. */
    val strict: Boolean,
    /** Whether the bound was derived over the explicitly widened tolerance model. */
    val toleranceEnvelope: Boolean = false,
)

internal class FiniteObjectiveBound(val evidence: SourceEvidence, val value: BigFraction)

internal fun strongestCoveredSourceBound(
    acceptedRoot: LinearSourceBound?,
    native: LinearSourceBound?,
    nativeCoversTolerance: Boolean,
): LinearSourceBound? {
    if (acceptedRoot == null) return native
    if (native == null || !(native.toleranceEnvelope || nativeCoversTolerance)) return acceptedRoot
    val comparison = native.value.compareTo(acceptedRoot.value)
    val stronger = when (acceptedRoot.sense) {
        ObjectiveSense.MINIMIZE -> comparison > 0
        ObjectiveSense.MAXIMIZE -> comparison < 0
    }
    return if (stronger || (comparison == 0 && native.strict && !acceptedRoot.strict)) native else acceptedRoot
}

internal fun finiteObjectiveBound(evidence: SourceEvidence?, mapping: SourceMapping?): FiniteObjectiveBound? {
    val claim = evidence?.claim as? SourceClaim.Bound ?: return null
    val value = (claim.value as? SourceValue.Rational)?.value ?: return null
    if (evidence.scope.condition != SourceCondition() ||
        evidence.scope.objective?.sense != ObjectiveSense.MINIMIZE ||
        mapping?.guarantees?.let { !it.objective || !it.reconstructability } == true
    ) return null
    return FiniteObjectiveBound(evidence, mapping?.objectiveAdjustment?.sourceValue(value) ?: value)
}

internal fun PreparedLinearSource.qualifyBound(
    evidence: SourceEvidence?,
    unrestricted: Boolean,
    finite: FiniteObjectiveBound? = null,
): LinearSourceBound? {
    val claim = evidence?.claim as? SourceClaim.Bound ?: return null
    val objective = view.source.objective ?: return null
    val expected = if (finite == null) objective.sense else ObjectiveSense.MINIMIZE
    if ((!view.exact && !acceptedModelExact) || !unrestricted || evidence.scope.condition != SourceCondition() ||
        evidence.scope.objective?.sense != expected
    ) return null
    var value = finite?.value ?: (claim.value as? SourceValue.Rational)?.value ?: return null
    if (finite != null && objective.sense == ObjectiveSense.MAXIMIZE) value = value.negated()
    return LinearSourceBound(value * view.objectiveScale.reciprocal(), objective.sense, claim.strict,
        toleranceEnvelope = acceptedModelExact)
}
