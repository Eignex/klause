package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import kotlin.math.abs
import kotlin.math.ln
import kotlin.math.nextDown
import kotlin.math.nextUp

@InternalKlauseApi
data class ExponentialBounds(val lower: Double, val upper: Double)

@InternalKlauseApi
fun numericalExponential(at: Double, step: () -> Unit = {}): ExponentialBounds {
    step()
    if (at == 0.0) return ExponentialBounds(1.0, 1.0)
    // e > 2 gives bounds past the binary64 overflow and underflow exponents.
    if (at >= 1024.0) return ExponentialBounds(Double.MAX_VALUE, Double.POSITIVE_INFINITY)
    if (at <= -1075.0) return ExponentialBounds(0.0, Double.MIN_VALUE)
    var reduced = abs(at)
    var squarings = 0
    while (reduced > 0.5) {
        step()
        reduced *= 0.5
        squarings++
    }
    var lowerTerm = 1.0
    var upperTerm = 1.0
    var lower = 1.0
    var upper = 1.0
    for (degree in 1..16) {
        step()
        lowerTerm = ((lowerTerm * reduced).nextDown() / degree).nextDown().coerceAtLeast(0.0)
        upperTerm = ((upperTerm * reduced).nextUp() / degree).nextUp()
        lower = (lower + lowerTerm).nextDown().coerceAtLeast(1.0)
        upper = (upper + upperTerm).nextUp()
    }
    // On [0, 1/2], the tail is less than twice the first omitted term.
    val firstOmitted = ((upperTerm * reduced).nextUp() / 17).nextUp()
    upper = (upper + (2.0 * firstOmitted).nextUp()).nextUp()
    if (at < 0.0) {
        val inverseLower = (1.0 / upper).nextDown()
        upper = (1.0 / lower).nextUp().coerceAtMost(1.0)
        lower = inverseLower
    }
    repeat(squarings) {
        step()
        lower = (lower * lower).nextDown().coerceAtLeast(0.0)
        upper = (upper * upper).nextUp()
    }
    return ExponentialBounds(lower, upper)
}

internal fun numericalLogarithmEndpoint(result: Double, upper: Boolean, step: () -> Unit): Double? {
    if (!result.isFinite() || result <= 0.0) return null
    if (result == 1.0) return 0.0
    // The logarithm proposes a side. Only an outward exponential bound justifies using it.
    val estimate = ln(result)
    val direction = if (upper) 1.0 else -1.0
    fun check(offset: Double): Double? {
        val candidate = estimate + direction * offset
        val image = numericalExponential(candidate, step)
        return candidate.takeIf { if (upper) image.lower >= result else image.upper <= result }
    }
    val inverse = check(maxOf(1.0, abs(estimate)) * 1e-12) ?: check(1.0)
    // The tangents at 1 for log(x) and log(1/x) retain the sign next to 1.
    val difference = result - 1.0
    val tangent = if (upper) difference.nextUp() else (difference.nextDown() / result).nextDown()
    return when {
        !tangent.isFinite() -> inverse
        inverse == null -> tangent
        upper -> minOf(inverse, tangent)
        else -> maxOf(inverse, tangent)
    }
}
