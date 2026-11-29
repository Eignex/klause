package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.optimization.LinearPinnedObjective
import com.eignex.klause.lp.optimization.LinearPinnedRefutation
import com.eignex.klause.solver.evidence.SourceClaim
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceDerivation
import com.eignex.klause.solver.evidence.SourceEvidence
import com.eignex.klause.solver.evidence.SourceInequality
import com.eignex.klause.solver.evidence.SourceIntegerRowAssumption
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.util.numbers.BigFraction

internal fun reduceLinearProofScope(
    source: SourceProofContext, evidence: SourceEvidence, pay: (Long) -> Boolean,
): SourceEvidence? {
    val scope = evidence.scope
    val root = source.scope
    if (scope.revision != root.revision || scope.objective != root.objective ||
        !pay(scope.condition.coordinateRestrictionCount + root.condition.coordinateRestrictionCount + 1L) ||
        !scope.condition.implies(root.condition)) return null
    val proof = when (val derivation = evidence.derivation) {
        is LinearPinnedRefutation -> derivation.conflict.takeIf { evidence.claim == SourceClaim.Refutation }
        is LinearPinnedObjective -> derivation.bound.takeIf { evidence.claim is SourceClaim.Bound }
        else -> null
    } ?: return null
    val lower = root.condition.lower.toMutableMap()
    val upper = root.condition.upper.toMutableMap()
    val rows = linkedSetOf<SourceInequality>()
    fun retainSide(coordinate: SourceCoordinate, isUpper: Boolean): Boolean {
        val value = scope.condition.boundValue(coordinate, isUpper) ?: return false
        val sides = if (isUpper) upper else lower
        sides[coordinate] = value
        return true
    }
    var visited = 0
    fun visit(term: SourceDerivation, depth: Int): Boolean {
        if (depth >= 32 || visited++ >= 128 || !pay(1L)) return false
        return when (term) {
            is SourceDerivation.Premise -> {
                val premise = source.premise(term.id) ?: return false
                val pins = premise.integerPins
                if (pins.isNotEmpty() && !pay(2L * pins.size)) return false
                for (coordinate in pins.keys) {
                    retainSide(coordinate, false)
                    retainSide(coordinate, true)
                }
                true
            }
            is SourceDerivation.Assumption -> retainSide(term.coordinate, term.upper)
            is SourceDerivation.Combination -> term.terms.all { visit(it.derivation, depth + 1) }
            is SourceDerivation.IntegerRounding -> visit(term.inequality, depth + 1)
            is SourceDerivation.MixedIntegerRounding ->
                visit(term.inequality, depth + 1) && term.bounds.all { visit(it, depth + 1) }
            is SourceIntegerRowAssumption -> {
                if (!pay(term.row.supportSize.toLong() + 1L) || term.row !in scope.condition.integerRows) return false
                rows += term.row
                true
            }
            else -> false
        }
    }
    if (!visit(proof, 0)) return null
    var condition = root.condition.copy(bools = scope.condition.bools, lower = lower, upper = upper)
    for (row in rows) condition = condition.integerBound(row)
    if (condition == scope.condition) return null
    return evidence.copy(scope = scope.copy(condition = condition))
}
