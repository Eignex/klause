package com.eignex.klause.solver.pipeline

import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.times

internal const val CAPACITY_RECOVERY_BITS = 4096

internal class CapacityClosureArithmeticUnavailable : RuntimeException()

internal class CapacityClosureArithmetic(private val funding: SourceLpFunding, private val control: ExecutionControl) {
    fun admit(value: BigFraction): BigFraction {
        control.charge(1L + bits(value) / Long.SIZE_BITS)
        return value
    }

    fun reserve(bytes: Long) {
        if (control() || !funding.reserveAllocation(bytes)) throw CapacityClosureArithmeticUnavailable()
    }

    fun add(left: BigFraction, right: BigFraction): BigFraction {
        if (left.isZero) return right
        if (right.isZero) return left
        pay(bits(left), bits(right))
        return admit(left + right)
    }

    fun subtract(left: BigFraction, right: BigFraction): BigFraction {
        if (right.isZero) return left
        pay(bits(left), bits(right))
        return admit(left - right)
    }

    fun multiply(left: BigFraction, right: BigFraction): BigFraction {
        if (left.isZero || right.isZero) return BigFraction.ZERO
        if (left == BigFraction.ONE) return right
        if (right == BigFraction.ONE) return left
        pay(bits(left), bits(right))
        return admit(left * right)
    }

    fun divide(left: BigFraction, right: BigFraction): BigFraction {
        check(!right.isZero)
        pay(bits(left), bits(right))
        return admit(left * right.reciprocal())
    }

    fun compare(left: BigFraction, right: BigFraction): Int {
        if (left.signum() != right.signum() || left.isZero) return left.signum().compareTo(right.signum())
        if (left.den == right.den) {
            control.charge(1L + maxOf(bits(left), bits(right)) / Long.SIZE_BITS)
            return left.compareTo(right)
        }
        pay(bits(left), bits(right))
        return left.compareTo(right)
    }

    fun negate(value: BigFraction): BigFraction {
        if (value.isZero) return value
        pay(bits(value), 0)
        return value.negated()
    }

    fun admitCombination(entries: Long, width: Int): Boolean {
        val words = (width + 63L) / Long.SIZE_BITS
        reserve(128L + entries * (128L + 6L * (2L * width + 9L) / Byte.SIZE_BITS))
        control.charge(entries * (1L + words * words))
        return !control()
    }

    fun includeDenominator(scale: BigInt, denominator: BigInt): BigInt {
        if (denominator == BIG_ONE || scale == denominator) return scale
        pay(bits(scale), bits(denominator))
        val next = (scale / scale.gcd(denominator)) * denominator
        bits(next)
        return next
    }

    fun scaleToInteger(value: BigFraction, scale: BigInt): BigInt {
        if (scale == value.den) return value.num
        pay(bits(value), bits(scale))
        val scaled = value.num * (scale / value.den)
        bits(scaled)
        return scaled
    }

    fun rounded(value: BigFraction): Double {
        val width = bits(value)
        if (value.den != BIG_ONE && width > 53) pay(width, 1075)
        return value.toDouble()
    }

    private fun bits(value: BigFraction): Int = maxOf(bits(value.num), bits(value.den))

    private fun bits(value: BigInt): Int {
        val width = value.magnitudeBitLength()
        if (width > CAPACITY_RECOVERY_BITS) throw CapacityClosureArithmeticUnavailable()
        return width
    }

    private fun pay(left: Int, right: Int) {
        val wordsLeft = (left + 63L) / Long.SIZE_BITS
        val wordsRight = (right + 63L) / Long.SIZE_BITS
        reserve(96L + 3L * (left + right + 9L) / Byte.SIZE_BITS)
        control.charge(1L + wordsLeft * wordsRight)
    }
}
