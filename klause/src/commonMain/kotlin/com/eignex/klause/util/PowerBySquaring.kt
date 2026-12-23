package com.eignex.klause.util

// `base` to a nonnegative `exponent`. `step` runs once per exponent bit, and the last square, which no bit
// would use, is never formed.
internal inline fun <T> powerBySquaring(
    base: T,
    one: T,
    exponent: Int,
    step: () -> Unit,
    multiply: (T, T) -> T,
): T {
    var result = one
    var square = base
    var remaining = exponent
    while (remaining != 0) {
        step()
        if (remaining and 1 != 0) result = multiply(result, square)
        remaining = remaining ushr 1
        if (remaining != 0) square = multiply(square, square)
    }
    return result
}
