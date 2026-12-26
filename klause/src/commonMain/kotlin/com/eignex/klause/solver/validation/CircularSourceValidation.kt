package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.util.CircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.outwardInterval
import com.eignex.util.numbers.BigFraction

internal fun SourceCircularFunction.circularValueBounds(
    argument: BigFraction,
    targetWidth: BigFraction,
    stop: ExecutionControl,
    decided: (RationalInterval) -> Boolean = { it.upper - it.lower <= targetWidth },
): RationalInterval? {
    val argumentBox = argument.outwardInterval() ?: return null
    val image = circularImage(function, argumentBox.lo, argumentBox.hi) { stop.charge(1L) }
    val fast = image?.let {
        RationalInterval(requireNotNull(BigFraction.ofDouble(it.lo)), requireNotNull(BigFraction.ofDouble(it.hi)))
    }
    if (fast != null && decided(fast)) return fast
    // Exact interval evaluation checks only this proposed coordinate in original source units.
    return try {
        refineCircularValue(function, argument, stop, decided) ?: fast
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        fast
    }
}

private fun refineCircularValue(
    function: CircularFunction,
    argument: BigFraction,
    stop: ExecutionControl,
    decided: (RationalInterval) -> Boolean,
): RationalInterval? {
    val point = RationalEnclosure.point(argument)
    val arithmetic = TranscendentalArithmetic(stop)
    var refined: RationalInterval? = null
    var terms = CIRCULAR_VALIDATION_INITIAL_TERMS
    while (true) {
        val current: RationalEnclosure? = when (function) {
            CircularFunction.SIN -> arithmetic.sin(point, terms)
            CircularFunction.COS -> arithmetic.cos(point, terms)
            CircularFunction.TAN -> {
                val cosine = arithmetic.cos(point, terms)
                if (cosine.contains(BigFraction.ZERO)) null
                else arithmetic.multiply(arithmetic.sin(point, terms), arithmetic.reciprocal(cosine))
            }
            CircularFunction.ASIN -> arithmetic.asin(point, terms)
            CircularFunction.ACOS -> arithmetic.acos(point, terms)
            CircularFunction.ATAN -> arithmetic.atan(point, terms)
        }
        if (current != null) {
            val interval = RationalInterval(current.lower, current.upper)
            refined = interval
            if (decided(interval)) return interval
        }
        if (terms > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) return refined
        terms *= 2
    }
}
