package com.eignex.klause.util

internal inline fun <Sum> linearRowActivity(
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
