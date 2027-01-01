package com.eignex.klause.evidence

import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Complete exact checker for a source consisting solely of declared coordinates and affine premises. */
class LinearSourceSemanticsChecker(
    coordinates: Set<SourceCoordinate>,
    premises: List<SourcePremise>,
) : SourceSemanticsChecker {
    private val coordinates = coordinates.toSet()
    private val premises = premises.toList()

    init {
        require(this.premises.all { it.inequality.coefficients.keys.all(this.coordinates::contains) })
        require(this.premises.all { premise ->
            premise.guards.keys.all {
                SourceCoordinate(SourceCoordinate.Kind.Boolean, it) in this.coordinates
            }
        })
        require(this.premises.all { premise -> premise.integerPins.keys.all(this.coordinates::contains) })
        for (kind in SourceCoordinate.Kind.entries) {
            val ids = this.coordinates.filter { it.kind == kind }.map { it.id }.sorted()
            require(ids == ids.indices.toList()) { "source coordinate declarations must be complete" }
        }
    }

    override fun witness(sample: Sample, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck =
        checked(cancellation) { evaluator -> point(sample, scope, evaluator) }

    private fun point(sample: Sample, scope: SourceScope, evaluator: ExactScalarEvaluator): SourceEvidenceCheck {
        if (sample.numBoolVars != count(SourceCoordinate.Kind.Boolean) ||
            sample.numIntVars != count(SourceCoordinate.Kind.Integer) ||
            sample.numRealVars != count(SourceCoordinate.Kind.Real)
        ) return SourceEvidenceCheck.Rejected("witness does not cover the original source coordinates")
        if (sample.numRealVars > 0 && sample.exactReals == null && sample.algebraicReals == null) {
            return SourceEvidenceCheck.Unavailable("real witness lacks exact coordinates")
        }
        val condition = scope.condition.checkWitness(sample, evaluator)
        if (condition != SourceEvidenceCheck.Checked) return condition
        for (premise in premises) {
            evaluator.step()
            if (!active(premise, sample)) continue
            val row = premise.inequality
            var value: ExactScalar = ExactScalar.Rational(BigFraction.ZERO)
            for ((id, coefficient) in row.coefficients) {
                value = evaluator.addProduct(value, at(sample, id), coefficient)
                    ?: return SourceEvidenceCheck.Unavailable(ALGEBRAIC_UNAVAILABLE)
            }
            val comparison = evaluator.compare(value, ExactScalar.Rational(row.rhs))
                ?: return SourceEvidenceCheck.Unavailable(ALGEBRAIC_UNAVAILABLE)
            if (comparison > 0 || (comparison == 0 && row.strict)) {
                return SourceEvidenceCheck.Rejected("witness violates an original-source premise")
            }
        }
        return SourceEvidenceCheck.Checked
    }

    private fun count(kind: SourceCoordinate.Kind): Int = coordinates.count { it.kind == kind }

    private fun active(premise: SourcePremise, sample: Sample): Boolean =
        premise.guards.all { (id, value) -> sample.boolValue(id) == value } &&
            premise.integerPins.all { (id, value) -> sample.exactIntValue(id.id) == value.num }

    private fun at(sample: Sample, id: SourceCoordinate): ExactScalar = checkNotNull(sample.exactAt(id))

    private inline fun checked(
        cancellation: ExecutionControl, action: (ExactScalarEvaluator) -> SourceEvidenceCheck,
    ): SourceEvidenceCheck = evidenceCheck(cancellation, "original-source", action)
}
