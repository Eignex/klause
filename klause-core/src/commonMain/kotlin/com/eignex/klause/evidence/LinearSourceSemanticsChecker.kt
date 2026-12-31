package com.eignex.klause.evidence

import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solution.Sample
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

/** Complete exact checker for a source consisting solely of declared coordinates and affine premises. */
class LinearSourceSemanticsChecker(
    coordinates: Set<SourceCoordinate>,
    premises: List<SourcePremise>,
    objective: Map<SourceCoordinate, BigFraction> = emptyMap(),
    private val objectiveConstant: BigFraction = BigFraction.ZERO,
) : SourceSemanticsChecker {
    private val coordinates = coordinates.toSet()
    private val premises = premises.toList()
    private val objective = objective.toMap()

    init {
        require(this.premises.all { it.inequality.coefficients.keys.all(this.coordinates::contains) })
        require(this.objective.keys.all(this.coordinates::contains))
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

    override fun objectiveEquals(
        sample: Sample, value: SourceValue, scope: SourceScope, cancellation: ExecutionControl,
    ): SourceEvidenceCheck = checked(cancellation) { evaluator ->
        val pointCheck = point(sample, scope, evaluator)
        if (pointCheck != SourceEvidenceCheck.Checked) return@checked pointCheck
        val expected = ExactScalar.of(value)
            ?: return@checked SourceEvidenceCheck.Unavailable("symbolic objective checker unavailable")
        var evaluated: ExactScalar = ExactScalar.Rational(objectiveConstant)
        for ((id, coefficient) in objective) {
            evaluated = evaluator.addProduct(evaluated, at(sample, id), coefficient)
                ?: return@checked SourceEvidenceCheck.Unavailable(ALGEBRAIC_UNAVAILABLE)
        }
        val comparison = evaluator.compare(evaluated, expected)
            ?: return@checked SourceEvidenceCheck.Unavailable(ALGEBRAIC_UNAVAILABLE)
        if (comparison == 0) SourceEvidenceCheck.Checked
        else SourceEvidenceCheck.Rejected("witness objective disagrees with the claimed bound")
    }

    override fun ray(claim: SourceClaim.Ray, scope: SourceScope, cancellation: ExecutionControl): SourceEvidenceCheck =
        checked(cancellation) { evaluator ->
            val pointCheck = point(claim.sample, scope, evaluator)
            if (pointCheck != SourceEvidenceCheck.Checked) return@checked pointCheck
            val direction = claim.direction
            if (direction.keys.any { it !in coordinates } || direction.any { (id, value) ->
                    (id.kind == SourceCoordinate.Kind.Boolean && !value.isZero) ||
                        (id.kind == SourceCoordinate.Kind.Integer && !value.isInteger)
                }
            ) return@checked SourceEvidenceCheck.Rejected("ray has invalid source coordinates or integer steps")
            for (row in premises) {
                evaluator.step()
                if (row.integerPins.keys.any { !(direction[it] ?: BigFraction.ZERO).isZero }) {
                    return@checked SourceEvidenceCheck.Unavailable("ray changes an integer source guard")
                }
                if (!active(row, claim.sample)) continue
                if (dot(row.inequality.coefficients, direction) > BigFraction.ZERO) {
                    return@checked SourceEvidenceCheck.Rejected("ray violates an original-source recession condition")
                }
            }
            if (scope.condition.lower.keys.any { (direction[it] ?: BigFraction.ZERO) < BigFraction.ZERO } ||
                scope.condition.upper.keys.any { (direction[it] ?: BigFraction.ZERO) > BigFraction.ZERO }
            ) return@checked SourceEvidenceCheck.Rejected("ray leaves the invocation restrictions")
            val objectiveScope = scope.objective
                ?: return@checked SourceEvidenceCheck.Rejected("ray has no objective scope")
            val slope = dot(objective, direction)
            val improves = if (objectiveScope.sense == ObjectiveSense.MINIMIZE) slope < BigFraction.ZERO
            else slope > BigFraction.ZERO
            if (improves) SourceEvidenceCheck.Checked
            else SourceEvidenceCheck.Rejected("ray does not improve the objective")
        }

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

    private fun dot(left: Map<SourceCoordinate, BigFraction>, right: Map<SourceCoordinate, BigFraction>): BigFraction =
        left.entries.fold(BigFraction.ZERO) { sum, (id, value) -> sum + value * (right[id] ?: BigFraction.ZERO) }

    private inline fun checked(
        cancellation: ExecutionControl, action: (ExactScalarEvaluator) -> SourceEvidenceCheck,
    ): SourceEvidenceCheck = evidenceCheck(cancellation, "original-source", action)
}
