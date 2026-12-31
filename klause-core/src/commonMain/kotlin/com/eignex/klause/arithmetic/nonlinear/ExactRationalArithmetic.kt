package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticExecution
import com.eignex.klause.util.work.ArithmeticInterrupted
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.powerBySquaring
import com.eignex.util.numbers.shl

internal class RationalInterrupted : ArithmeticInterrupted()
internal class RationalResourceLimit : ArithmeticResourceLimit()

@InternalKlauseApi
open class ExactRationalArithmetic(
    cancellation: ExecutionControl = ExecutionControl.Never,
    // Uncapped by default; caller work budget bounds wide values while explicit callers may still set a bit cap.
    protected val maximumBits: Int? = null,
    protected val maximumWork: Long? = null,
) {
    val execution = ArithmeticExecution(cancellation) { onInterrupted() }
    var work: Long = 0
        private set

    init {
        require((maximumBits == null || maximumBits > 0) && (maximumWork == null || maximumWork >= 0))
    }

    protected open fun onInterrupted(): Nothing = throw RationalInterrupted()

    protected open fun onResourceLimit(): Nothing = throw RationalResourceLimit()

    open fun boxArithmetic(terms: Int): ExactBoxArithmetic = ExactBoxArithmetic(this, terms)

    fun step() {
        execution.step {
            if ((maximumWork != null && work >= maximumWork) || work == Long.MAX_VALUE) {
                onResourceLimit()
            }
            work++
        }
    }

    private fun bits(value: BigFraction): Long = value.maxBitLength().toLong()

    protected fun admitBits(bits: Long) {
        if (bits <= EXACT_RATIONAL_CHECKPOINT_BITS) return
        execution.boundary()
        var remaining = bits / Long.SIZE_BITS
        while (remaining > 0L) {
            val chunk = minOf(remaining, Int.MAX_VALUE.toLong()).toInt()
            val admitted = minOf(
                chunk.toLong(),
                maximumWork?.let { (it - work).coerceAtLeast(0L) } ?: Long.MAX_VALUE,
                Long.MAX_VALUE - work,
            ).toInt()
            execution.advance(admitted) { count -> work += count.toLong() }
            if (admitted < chunk) onResourceLimit()
            remaining -= chunk.toLong()
        }
    }

    private fun prepare(left: BigFraction, right: BigFraction) {
        step()
        // Cross products are bounded before allocation, even when later cancellation would reduce them.
        val productBits = bits(left) + bits(right) + 1
        if (productBits > Int.MAX_VALUE || (maximumBits != null && productBits > maximumBits)) {
            onResourceLimit()
        }
        if (productBits > EXACT_RATIONAL_CHECKPOINT_BITS) {
            admitBits(productBits)
        } else {
            execution.pollingCost((productBits / Long.SIZE_BITS).toInt())
        }
    }

    fun add(left: BigFraction, right: BigFraction): BigFraction = execution.operation {
        prepare(left, right)
        return@operation left + right
    }

    fun multiply(left: BigFraction, right: BigFraction): BigFraction = execution.operation {
        prepare(left, right)
        return@operation left * right
    }

    fun divide(left: BigFraction, right: BigFraction): BigFraction = execution.operation {
        prepare(left, right)
        if (right == BigFraction.ONE) return@operation left
        return@operation left * right.reciprocal()
    }

    fun dyadicGrid(shift: Long): BigFraction = execution.operation {
        step()
        val bitLimit = maximumBits?.toLong() ?: Int.MAX_VALUE.toLong()
        if (shift >= bitLimit || shift <= -bitLimit) onResourceLimit()
        admitBits(if (shift < 0L) -shift else shift)
        return@operation if (shift >= 0L) BigFraction.ofInteger(BIG_ONE shl shift.toInt())
        else BigFraction.of(BIG_ONE, BIG_ONE shl -shift.toInt())
    }

    fun add(left: RationalEnclosure, right: RationalEnclosure): RationalEnclosure = execution.operation {
        RationalEnclosure(
            add(left.lower, right.lower), add(left.upper, right.upper),
        )
    }

    fun negate(value: RationalEnclosure): RationalEnclosure = execution.operation {
        step()
        return@operation RationalEnclosure(value.upper.negated(), value.lower.negated())
    }

    fun multiply(left: RationalEnclosure, right: RationalEnclosure): RationalEnclosure = execution.operation {
        val products = listOf(
            multiply(left.lower, right.lower), multiply(left.lower, right.upper),
            multiply(left.upper, right.lower), multiply(left.upper, right.upper),
        )
        return@operation RationalEnclosure(
            products.reduce { a, b -> minimum(a, b) }, products.reduce { a, b -> maximum(a, b) },
        )
    }

    fun reciprocal(value: RationalEnclosure): RationalEnclosure = execution.operation {
        step()
        require(!value.contains(BigFraction.ZERO))
        return@operation RationalEnclosure(divide(BigFraction.ONE, value.upper), divide(BigFraction.ONE, value.lower))
    }

    fun power(value: RationalEnclosure, exponent: Int): RationalEnclosure = execution.operation {
        require(exponent >= 0)
        step()
        return@operation powerBySquaring(value, RationalEnclosure.point(BigFraction.ONE), exponent, {}) { a, b ->
            multiply(a, b)
        }
    }

    protected fun minimum(a: BigFraction, b: BigFraction): BigFraction = if (a <= b) a else b

    protected fun maximum(a: BigFraction, b: BigFraction): BigFraction = if (a >= b) a else b
}
