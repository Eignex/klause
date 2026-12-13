package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.arithmetic.transcendental.circularImage
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.outwardInterval
import com.eignex.util.numbers.BigFraction

internal fun SourceCircularFunction.circularValueBounds(
    argument: BigFraction,
    targetWidth: BigFraction,
    stop: ExecutionControl,
): RationalInterval? {
    val argumentBox = argument.outwardInterval() ?: return null
    val image = circularImage(function, argumentBox.lo, argumentBox.hi) { stop.charge(1L) }
    val fast = image?.let {
        RationalInterval(requireNotNull(BigFraction.ofDouble(it.lo)), requireNotNull(BigFraction.ofDouble(it.hi)))
    }
    if (fast != null && fast.upper - fast.lower <= targetWidth) return fast
    // Exact interval evaluation checks only this proposed coordinate in original source units.
    return try {
        refineCircularValue(function, argument, targetWidth, stop) ?: fast
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        fast
    }
}

private fun refineCircularValue(
    function: CircularFunction,
    argument: BigFraction,
    targetWidth: BigFraction,
    stop: ExecutionControl,
): RationalInterval? {
    val point = RationalEnclosure.point(argument)
    val arithmetic = TranscendentalArithmetic(stop)
    var refined: RationalEnclosure? = null
    for (terms in listOf(16, 32, 64)) {
        refined = when (function) {
            CircularFunction.SIN -> arithmetic.sin(point, terms)
            CircularFunction.COS -> arithmetic.cos(point, terms)
            CircularFunction.TAN -> {
                val cosine = arithmetic.cos(point, terms)
                if (cosine.contains(BigFraction.ZERO)) continue
                arithmetic.multiply(arithmetic.sin(point, terms), arithmetic.reciprocal(cosine))
            }
            CircularFunction.ASIN -> arithmetic.asin(point, terms)
            CircularFunction.ACOS -> arithmetic.acos(point, terms)
            CircularFunction.ATAN -> arithmetic.atan(point, terms)
        }
        if (refined.upper - refined.lower <= targetWidth) break
    }
    return refined?.let { RationalInterval(it.lower, it.upper) }
}
