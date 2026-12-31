package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
data class RationalEnclosure(val lower: BigFraction, val upper: BigFraction) {
    init {
        require(lower <= upper)
    }

    val isPoint: Boolean get() = lower == upper

    fun contains(value: BigFraction): Boolean = lower <= value && value <= upper

    // Outward dyadics keep a composed series from raising an earlier series' large denominators to new powers.
    fun roundedOutward(terms: Int, arithmetic: ExactRationalArithmetic): RationalEnclosure {
        val precision = 3L * terms + 20L
        fun round(value: BigFraction, upper: Boolean): BigFraction {
            val numeratorBits = value.numeratorBitLength()
            val denominatorBits = value.denominatorBitLength()
            if (value.isZero || denominatorBits <= precision) return value
            val shift = precision + denominatorBits - numeratorBits
            val grid = arithmetic.dyadicGrid(shift)
            val scaled = arithmetic.multiply(value, grid)
            val rounded = if (upper) scaled.ceil() else scaled.floor()
            return arithmetic.divide(rounded, grid)
        }
        return RationalEnclosure(round(lower, upper = false), round(upper, upper = true))
    }

    @InternalKlauseApi
    companion object {
        fun point(value: BigFraction): RationalEnclosure = RationalEnclosure(value, value)
        val UNIT = RationalEnclosure(BigFraction.MINUS_ONE, BigFraction.ONE)
    }
}
