package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun logarithmValueBounds(
    argument: BigFraction,
    stop: ExecutionControl,
    base: BigFraction? = null,
): RationalInterval? = try {
    val arithmetic = TranscendentalArithmetic(stop)
    val natural = arithmetic.log(RationalEnclosure.point(argument), 18)
    val value = if (base == null) natural else {
        val scale = arithmetic.log(RationalEnclosure.point(base), 18)
        if (scale.contains(BigFraction.ZERO)) null
        else arithmetic.multiply(natural, arithmetic.reciprocal(scale))
    }
    value?.let { RationalInterval(it.lower, it.upper) }
} catch (_: TranscendentalInterrupted) {
    null
} catch (_: TranscendentalResourceLimit) {
    null
}
