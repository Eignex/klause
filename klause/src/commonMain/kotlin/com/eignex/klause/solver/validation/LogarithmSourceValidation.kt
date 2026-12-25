package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.util.numbers.BigFraction

internal fun logarithmValueBounds(
    argument: BigFraction,
    stop: ExecutionControl,
    base: BigFraction? = null,
): RationalInterval? = try {
    val arithmetic = TranscendentalArithmetic(stop)
    val natural = arithmetic.log(RationalEnclosure.point(argument), LOGARITHM_VALIDATION_TERMS)
    val value = if (base == null) natural else {
        val scale = arithmetic.log(RationalEnclosure.point(base), LOGARITHM_VALIDATION_TERMS)
        if (scale.contains(BigFraction.ZERO)) null
        else arithmetic.multiply(natural, arithmetic.reciprocal(scale))
    }
    value?.let { RationalInterval(it.lower, it.upper) }
} catch (_: TranscendentalInterrupted) {
    null
} catch (_: TranscendentalResourceLimit) {
    null
}
