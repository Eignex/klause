package com.eignex.klause.solver.pipeline

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceEvidence
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.presolve.SourceMapping
import com.eignex.util.numbers.BigFraction

internal class FiniteObjectiveBound(val evidence: SourceEvidence, val value: BigFraction)

internal fun finiteObjectiveBound(evidence: SourceEvidence?, mapping: SourceMapping?): FiniteObjectiveBound? {
    val claim = evidence?.claim as? SourceClaim.Bound ?: return null
    val value = (claim.value as? SourceValue.Rational)?.value ?: return null
    if (evidence.scope.condition != SourceCondition() ||
        evidence.scope.objective?.sense != ObjectiveSense.MINIMIZE ||
        mapping?.guarantees?.let { !it.objective || !it.reconstructability } == true
    ) return null
    return FiniteObjectiveBound(evidence, mapping?.objectiveAdjustment?.sourceValue(value) ?: value)
}
