package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.polynomial.RationalInterval
import com.eignex.klause.arithmetic.transcendental.RationalEnclosure
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal fun logarithmValueBounds(argument: BigFraction, stop: ExecutionControl): RationalInterval? = try {
    val value = TranscendentalArithmetic(stop).log(RationalEnclosure.point(argument), 18)
    RationalInterval(value.lower, value.upper)
} catch (_: TranscendentalInterrupted) {
    null
} catch (_: TranscendentalResourceLimit) {
    null
}
