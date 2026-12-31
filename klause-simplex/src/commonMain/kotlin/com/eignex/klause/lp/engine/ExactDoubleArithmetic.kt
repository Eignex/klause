package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.numeric.isExactProduct
import com.eignex.klause.util.numeric.isExactSum

// Records whether any binary64 sum or product rounded. An operation outside the range of the error-free checks counts
// as rounded, which only sends a value to the exact rational recomputation.
@InternalKlauseApi
class ExactDoubleArithmetic {
    var rounded = false
        private set

    fun reset() {
        rounded = false
    }

    fun sum(a: Double, b: Double): Double {
        val sum = a + b
        if (!rounded && !isExactSum(a, b, sum)) rounded = true
        return sum
    }

    fun product(a: Double, b: Double): Double {
        val product = a * b
        if (!rounded && !isExactProduct(a, b, product)) rounded = true
        return product
    }
}
