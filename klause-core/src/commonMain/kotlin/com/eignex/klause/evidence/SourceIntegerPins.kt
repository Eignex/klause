package com.eignex.klause.evidence

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
enum class IntegerPinStatus { Established, Inactive, Unresolved }

@InternalKlauseApi
class SourceIntegerBounds(
    private val lower: Map<SourceCoordinate, BigFraction>,
    private val upper: Map<SourceCoordinate, BigFraction>,
) {
    fun status(pins: Map<SourceCoordinate, BigFraction>): IntegerPinStatus {
        if (pins.any { (id, value) ->
                lower[id]?.let { it > value } == true ||
                    upper[id]?.let { it < value } == true
            }) return IntegerPinStatus.Inactive
        return if (pins.all { (id, value) ->
                lower[id]?.let { it >= value } == true &&
                    upper[id]?.let { it <= value } == true
            }) IntegerPinStatus.Established
        else IntegerPinStatus.Unresolved
    }

    fun split(pins: Map<SourceCoordinate, BigFraction>): Pair<SourceCoordinate, BigFraction>? {
        if (status(pins) != IntegerPinStatus.Unresolved) return null
        val (id, value) = pins.entries.first { (id, value) ->
            lower[id]?.let { it >= value } != true || upper[id]?.let { it <= value } != true
        }
        return id to if (lower[id]?.let { it >= value } == true) value else value - BigFraction.ONE
    }
}

@InternalKlauseApi
fun SourceProofContext.integerPinBounds(
    condition: SourceCondition, cancellation: ExecutionControl,
): SourceIntegerBounds? {
    val lower = linkedMapOf<SourceCoordinate, BigFraction>()
    val upper = linkedMapOf<SourceCoordinate, BigFraction>()
    fun bound(id: SourceCoordinate, value: BigFraction, isUpper: Boolean, strict: Boolean = false) {
        if (id.kind != SourceCoordinate.Kind.Integer) return
        val ceiling = value.ceil()
        val floor = value.floor()
        val rounded = if (isUpper) {
            if (strict) ceiling - BigFraction.ONE else floor
        } else if (strict) floor + BigFraction.ONE else ceiling
        val bounds = if (isUpper) upper else lower
        val previous = bounds[id]
        if (previous == null || if (isUpper) rounded < previous else rounded > previous) bounds[id] = rounded
    }
    condition.forEachNumericBound { id, value, isUpper ->
        if (cancellation.stoppedAfter(scalarWork(value, BigFraction.ONE))) return null
        bound(id, value, isUpper)
    }
    // Conditional rows cannot establish their own pins or activate each other circularly.
    var cancelled = false
    allPremises { _, premise ->
        if (cancellation.stoppedAfter(1L + premise.guardCount)) {
            cancelled = true
            return@allPremises false
        }
        if (premise.integerPinCount != 0 || !premise.guardsHold(condition)) return@allPremises true
        val row = premise.inequality
        if (row.supportSize != 1) return@allPremises true
        row.forEachCoefficient { id, coefficient ->
            if (id.kind == SourceCoordinate.Kind.Integer && !coefficient.isZero) {
                if (cancellation.stoppedAfter(scalarWork(row.rhs, coefficient))) {
                    cancelled = true
                    return@forEachCoefficient false
                }
                bound(id, row.rhs * coefficient.reciprocal(), coefficient > BigFraction.ZERO, row.strict)
            }
            true
        }
        !cancelled
    }
    return if (cancelled || cancellation.stoppedAfter()) null else SourceIntegerBounds(lower, upper)
}
