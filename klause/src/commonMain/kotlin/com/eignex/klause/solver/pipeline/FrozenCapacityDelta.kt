package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.evidence.SourceCoordinate
import com.eignex.klause.solver.evidence.SourceEvidenceCheck
import com.eignex.klause.solver.evidence.SourceProofContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction

internal fun checkFrozenCapacityDelta(
    source: SourceProofContext,
    checkedCenter: Sample,
    moved: Sample,
    control: ExecutionControl,
    arithmetic: CapacityClosureArithmetic,
    delegatedCheckBytes: Long,
    observe: (String, Long) -> Unit,
): SourceEvidenceCheck? {
    val scope = source.scope.condition
    val before = checkedCenter.exactReals ?: return null
    val after = moved.exactReals ?: return null
    if (scope.coordinateRestrictionCount != 0L || scope.hasIntegerRows ||
        moved.numIntVars != checkedCenter.numIntVars || after.size != before.size ||
        moved.numBoolVars != checkedCenter.numBoolVars
    ) return null
    for (id in 0 until moved.numBoolVars) {
        control.charge(1L)
        if (checkedCenter.boolValue(id) != moved.boolValue(id)) return null
    }
    arithmetic.reserve(128L + 16L * (moved.numIntVars.toLong() + after.size))
    val closed = BooleanArray(moved.numIntVars)
    for (id in closed.indices) {
        control.charge(4L)
        val start = checkedCenter.exactIntValue(id)
        val end = moved.exactIntValue(id)
        if (start == end) continue
        if (start != BIG_ONE || end.signum() != 0) return null
        closed[id] = true
    }
    val realDeltas = Array(after.size) { id ->
        control.charge(1L)
        if (before[id] == after[id]) BigFraction.ZERO else arithmetic.subtract(after[id], before[id])
    }
    var status: SourceEvidenceCheck? = null
    val checked = source.allPremises { _, premise ->
        control.charge(1L)
        if (control() || premise.guardCount != 0 || premise.integerPinCount != 0) return@allPremises false
        var drift = BigFraction.ZERO
        premise.inequality.forEachCoefficient { coordinate, coefficient ->
            control.charge(1L)
            drift = when (coordinate.kind) {
                SourceCoordinate.Kind.Boolean -> drift
                SourceCoordinate.Kind.Integer -> if (closed[coordinate.id]) {
                    arithmetic.subtract(drift, coefficient)
                } else drift
                SourceCoordinate.Kind.Real -> arithmetic.add(drift,
                    arithmetic.multiply(coefficient, realDeltas[coordinate.id]))
            }
            true
        }
        observe("DeltaPremises", 1L)
        if (drift.signum() <= 0) return@allPremises true
        observe("DeltaRemeasuredPremises", 1L)
        var lhs = BigFraction.ZERO
        premise.inequality.forEachCoefficient { coordinate, coefficient ->
            control.charge(1L)
            val value = when (coordinate.kind) {
                SourceCoordinate.Kind.Boolean ->
                    if (moved.boolValue(coordinate.id)) BigFraction.ONE else BigFraction.ZERO
                SourceCoordinate.Kind.Integer -> BigFraction.of(moved.exactIntValue(coordinate.id), BIG_ONE)
                SourceCoordinate.Kind.Real -> after[coordinate.id]
            }
            lhs = arithmetic.add(lhs, arithmetic.multiply(value, coefficient))
            true
        }
        val row = premise.inequality
        val compared = arithmetic.compare(lhs, row.rhs)
        if (compared < 0 || (compared == 0 && !row.strict)) true
        else {
            status = SourceEvidenceCheck.Rejected("checked-center delta violates a working premise")
            false
        }
    }
    if (!checked || control()) return status
    val delegated = source.semanticsChecker ?: return SourceEvidenceCheck.Checked
    arithmetic.reserve(delegatedCheckBytes)
    return delegated.witness(moved, source.scope, control)
}
