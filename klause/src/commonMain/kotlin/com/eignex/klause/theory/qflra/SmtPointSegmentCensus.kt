package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.strongerThan
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction

internal class SmtPointSegmentCensus(
    private val first: List<BigFraction>,
    private val second: List<BigFraction>,
    private val stop: ExecutionControl,
) {
    private val arithmetic = MixedPointArithmetic(stop)
    private var lower = ExactLpSide(ExactLpNumber.of(0L), strict = true)
    private var upper = ExactLpSide(ExactLpNumber.of(1L), strict = true)

    fun restrict(column: Int, term: Map<Int, BigFraction>?, bounds: ExactLpBounds): Boolean? {
        if (stop.pollStop()) return null
        if (bounds.lower == null && bounds.upper == null) return true
        val start = if (term == null) first[column] else activity(first, term) ?: return null
        val end = if (term == null) second[column] else activity(second, term) ?: return null
        val above = bounds.lower?.let { restrictSide(start, end, it, false) ?: return null }
        if (above == false) return false
        return bounds.upper?.let { restrictSide(start, end, it, true) ?: return null } ?: true
    }

    private fun restrictSide(start: BigFraction, end: BigFraction, side: ExactLpSide, isUpper: Boolean): Boolean? {
        val bound = side.number.value
        if (!arithmetic.admitted(bound) || !arithmetic.admitted(start) || !arithmetic.admitted(end)) return null
        val startHolds = holds(start, bound, isUpper, side.strict)
        val endHolds = holds(end, bound, isUpper, side.strict)
        if (startHolds == endHolds) return startHolds
        val shift = arithmetic.subtractProduct(end, BigFraction.ONE, start) ?: return null
        val gap = arithmetic.subtractProduct(bound, BigFraction.ONE, start) ?: return null
        val crossing = arithmetic.quotient(gap, shift) ?: return null
        val endpoint = ExactLpSide(ExactLpNumber.of(crossing), side.strict)
        if (startHolds) {
            if (endpoint.strongerThan(upper, true)) upper = endpoint
        } else if (endpoint.strongerThan(lower, false)) {
            lower = endpoint
        }
        return ExactLpBounds(lower, upper).consistent
    }

    private fun holds(value: BigFraction, bound: BigFraction, upper: Boolean, strict: Boolean): Boolean =
        (if (upper) value < bound else value > bound) || (!strict && value == bound)

    private fun activity(point: List<BigFraction>, term: Map<Int, BigFraction>): BigFraction? {
        var negative = BigFraction.ZERO
        for ((column, coefficient) in term) {
            negative = arithmetic.subtractProduct(negative, coefficient, point[column]) ?: return null
        }
        return negative.negated()
    }
}
