package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.real.ExactRealArithmetic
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
    exactCandidates: () -> List<BigFraction> = { emptyList() },
    decided: (RationalInterval) -> Boolean = { true },
): RationalInterval? {
    if (stop()) return null
    if (argument == BigFraction.ONE) return RationalInterval(BigFraction.ZERO, BigFraction.ZERO)
    if (base != null && argument == base) return RationalInterval(BigFraction.ONE, BigFraction.ONE)
    val arithmetic = TranscendentalArithmetic(stop)
    val point = RationalEnclosure.point(argument)
    val basePoint = base?.let(RationalEnclosure::point)
    var last: RationalInterval? = null
    var checkedExact = false
    var terms = LOGARITHM_VALIDATION_INITIAL_TERMS
    return try {
        while (true) {
            val natural = arithmetic.log(point, terms)
            val interval = if (basePoint == null) {
                RationalInterval(natural.lower, natural.upper)
            } else {
                val scale = arithmetic.log(basePoint, terms)
                if (scale.contains(BigFraction.ZERO)) null
                else arithmetic.multiply(natural, arithmetic.reciprocal(scale)).let {
                    RationalInterval(it.lower, it.upper)
                }
            }
            if (interval != null) {
                last = interval
                if (decided(interval)) return interval
                if (base != null && !checkedExact) {
                    checkedExact = true
                    for (candidate in exactCandidates()) {
                        if (candidate < interval.lower || candidate > interval.upper) continue
                        val matched = exactPowerEquals(base, candidate, argument, stop) ?: return null
                        if (matched) return RationalInterval(candidate, candidate)
                    }
                }
            }
            if (terms > ExactRealArithmetic.MAX_ENCLOSURE_TERMS / 2) return last
            terms *= 2
        }
        @Suppress("UNREACHABLE_CODE")
        last
    } catch (_: TranscendentalInterrupted) {
        null
    } catch (_: TranscendentalResourceLimit) {
        last
    }
}
