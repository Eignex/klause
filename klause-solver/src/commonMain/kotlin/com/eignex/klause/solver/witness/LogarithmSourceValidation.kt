package com.eignex.klause.solver.witness
import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.solver.validation.LOGARITHM_VALIDATION_INITIAL_TERMS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalInterval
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
    val point = RationalEnclosure.point(argument)
    val basePoint = base?.let(RationalEnclosure::point)
    var checkedExact = false
    return refineBounds(stop, LOGARITHM_VALIDATION_INITIAL_TERMS, decided = { interval ->
        val settled = decided(interval)
        if (!settled && base != null && !checkedExact) {
            checkedExact = true
            for (candidate in exactCandidates()) {
                if (candidate < interval.lower || candidate > interval.upper) continue
                val matched = exactPowerEquals(base, candidate, argument, stop) ?: return null
                if (matched) return RationalInterval(candidate, candidate)
            }
        }
        settled
    }) { arithmetic, terms ->
        val natural = arithmetic.log(point, terms)
        val scale = basePoint?.let { arithmetic.log(it, terms) }
        when {
            scale == null -> natural
            scale.contains(BigFraction.ZERO) -> null
            else -> arithmetic.multiply(natural, arithmetic.reciprocal(scale))
        }
    }
}
