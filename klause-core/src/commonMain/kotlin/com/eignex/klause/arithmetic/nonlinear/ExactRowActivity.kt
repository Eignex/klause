package com.eignex.klause.arithmetic.nonlinear

import com.eignex.klause.InternalKlauseApi
import com.eignex.util.numbers.BigFraction

// The sum of a row's terms while each of them ranges over a box. A term that was never added counts as zero.
@InternalKlauseApi
class ExactRowActivity(size: Int) {
    private val least = End(size)
    private val greatest = End(size)

    val range: ExactBox get() = ExactBox(least.value, greatest.value)

    fun add(k: Int, term: ExactBox) {
        least.add(k, term.lower)
        greatest.add(k, term.upper)
    }

    // False when no sum lies between [lower] and [upper], where null is an open side.
    fun reaches(
        lower: BigFraction?,
        upper: BigFraction?,
        strictLower: Boolean = false,
        strictUpper: Boolean = false,
    ): Boolean {
        val most = greatest.value
        val fewest = least.value
        val belowLower = lower != null && most != null && (most < lower || (strictLower && most == lower))
        val aboveUpper = upper != null && fewest != null && (fewest > upper || (strictUpper && fewest == upper))
        return !belowLower && !aboveUpper
    }

    // The values that term [k] can take while the others bring the sum between [lower] and [upper].
    fun remainder(k: Int, lower: BigFraction?, upper: BigFraction?): ExactBox = ExactBox(
        lower?.let { bound -> greatest.without(k)?.let { bound - it } },
        upper?.let { bound -> least.without(k)?.let { bound - it } },
    )

    // One end of the sum, where a null term is infinite.
    private class End(size: Int) {
        private val terms = arrayOfNulls<BigFraction>(size)
        private var sum = BigFraction.ZERO
        private var infinite = 0

        val value: BigFraction? get() = sum.takeIf { infinite == 0 }

        fun add(k: Int, term: BigFraction?) {
            terms[k] = term
            if (term != null) sum += term else infinite++
        }

        // The end over every term but [k].
        fun without(k: Int): BigFraction? {
            val term = terms[k] ?: return sum.takeIf { infinite == 1 }
            return if (infinite == 0) sum - term else null
        }
    }
}
