package com.eignex.klause.theory.qflra

import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal class MixedPointArithmetic(private val stop: ExecutionControl) {
    fun admitted(value: BigFraction): Boolean {
        val bits = value.maxBitLength()
        val units = 1L + bits / Long.SIZE_BITS
        stop.charge(units)
        return !stop.pollStop(units.coerceAtMost(Int.MAX_VALUE.toLong()).toInt())
    }

    fun satisfies(point: List<BigFraction>, rows: List<ExactRationalInequality>): Boolean {
        if (!point.all(::admitted)) return false
        for (row in rows) {
            var slack = row.rhs
            if (!admitted(slack)) return false
            for (index in row.columns.indices) {
                slack = subtractProduct(slack, row.coefficients[index], point[row.columns[index]]) ?: return false
            }
            if (if (row.strict) slack <= BigFraction.ZERO else slack < BigFraction.ZERO) return false
        }
        return !stop()
    }

    private fun preflight(left: BigFraction, right: BigFraction): Boolean {
        val bits = left.maxBitLength().toLong() + right.maxBitLength() + 2L
        val words = bits / Long.SIZE_BITS + 1L
        val units = saturatedAdd(bits, words * words)
        stop.charge(units)
        return bits <= Int.MAX_VALUE && !stop.pollStop(units.coerceAtMost(Int.MAX_VALUE.toLong()).toInt())
    }

    fun quotient(value: BigFraction, divisor: BigFraction): BigFraction? {
        if (divisor.isZero) return null
        val inverse = divisor.reciprocal()
        if (!preflight(value, inverse)) return null
        return (value * inverse).takeIf(::admitted)
    }

    fun subtractProduct(value: BigFraction, left: BigFraction, right: BigFraction): BigFraction? {
        if (!preflight(left, right)) return null
        val product = left * right
        if (!admitted(product) || !preflight(value, product)) return null
        return (value - product).takeIf(::admitted)
    }
}
