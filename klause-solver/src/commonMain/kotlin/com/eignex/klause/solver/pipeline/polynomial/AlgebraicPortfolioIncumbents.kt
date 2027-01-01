package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialInterrupted
import com.eignex.klause.arithmetic.polynomial.PolynomialResource
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.portfolio.PortfolioIncumbents
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.numeric.ceilingDouble
import com.eignex.util.concurrent.Mutex
import com.eignex.util.numbers.BigFraction

internal fun PortfolioIncumbents.Companion.algebraic(
    valueOf: (MinimizeResult.WithSample) -> AlgebraicReal?,
    arithmetic: AlgebraicArithmetic,
    onResource: (PolynomialResource) -> Unit = {},
): PortfolioIncumbents<AlgebraicReal> = mappedAlgebraic(valueOf, { it }, arithmetic, onResource)

internal fun <V> PortfolioIncumbents.Companion.mappedAlgebraic(
    valueOf: (MinimizeResult.WithSample) -> V?,
    exactValue: (V) -> AlgebraicReal,
    arithmetic: AlgebraicArithmetic,
    onResource: (PolynomialResource) -> Unit = {},
): PortfolioIncumbents<V> {
    val lock = Mutex()
    fun <T> checked(action: () -> T): T? = try {
        action()
    } catch (_: PolynomialInterrupted) {
        null
    } catch (stop: PolynomialResourceLimit) {
        onResource(stop.resource)
        null
    }
    return PortfolioIncumbents(
        valueOf = { lock.withLock { checked { valueOf(it) } } },
        improves = { candidate, standing ->
            lock.withLock {
                checked {
                    arithmetic.compare(exactValue(candidate), exactValue(standing))
                }?.let { it < 0 } == true
            }
        },
        approximateValue = { item ->
            val value = exactValue(item)
            value.rational?.toDouble() ?: ((value.lowerBound + value.upperBound) *
                BigFraction.ofLong(2).reciprocal()).toDouble()
        },
        gain = { standing, candidate ->
            (exactValue(standing).lowerBound - exactValue(candidate).upperBound).toDouble().coerceAtLeast(0.0)
        },
        upperBound = { exactValue(it).upperBound.ceilingDouble() },
    )
}
