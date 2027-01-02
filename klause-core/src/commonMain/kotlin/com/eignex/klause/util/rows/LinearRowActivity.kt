package com.eignex.klause.util.rows

import com.eignex.klause.InternalKlauseApi

@InternalKlauseApi
inline fun <Sum> linearRowActivity(
    size: Int,
    initial: Sum,
    maximum: Boolean,
    coefficient: (Int) -> Long,
    bound: (Int, Boolean) -> Long,
    addProduct: (Sum, Long, Long) -> Sum,
): Sum {
    var total = initial
    for (index in 0 until size) {
        val weight = coefficient(index)
        if (weight == 0L) continue
        val upper = (weight > 0L) == maximum
        total = addProduct(total, weight, bound(index, upper))
    }
    return total
}

@InternalKlauseApi
inline fun <Coefficient, Bounds, Sum, Result> linearRowExtrema(
    size: Int,
    initial: Sum,
    coefficient: (Int) -> Coefficient,
    bounds: (Int) -> Bounds,
    nonNegative: (Coefficient) -> Boolean,
    endpoint: (Bounds, Boolean) -> Long,
    addProduct: (Sum, Coefficient, Long) -> Sum,
    finish: (Sum, Sum) -> Result,
): Result {
    var minimum = initial
    var maximum = initial
    for (index in 0 until size) {
        val weight = coefficient(index)
        val domain = bounds(index)
        val maximumUsesUpper = nonNegative(weight)
        minimum = addProduct(minimum, weight, endpoint(domain, !maximumUsesUpper))
        maximum = addProduct(maximum, weight, endpoint(domain, maximumUsesUpper))
    }
    return finish(minimum, maximum)
}
