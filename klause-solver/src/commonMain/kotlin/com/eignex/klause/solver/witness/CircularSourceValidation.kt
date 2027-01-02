package com.eignex.klause.solver.witness
import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.arithmetic.nonlinear.circularImage
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.solver.validation.CIRCULAR_VALIDATION_INITIAL_TERMS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.outwardInterval
import com.eignex.klause.util.real.CircularFunction
import com.eignex.klause.util.real.RationalInterval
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
    val point = RationalEnclosure.point(argument)
    return refineBounds(stop, CIRCULAR_VALIDATION_INITIAL_TERMS, fast, decided) { arithmetic, terms ->
        when (function) {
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
    }
}
