package com.eignex.klause.util

import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ln
import kotlin.math.nextUp
import kotlin.math.roundToInt
import kotlin.math.sqrt

// A real measured in binary64: the unevaluated pair `hi + lo` lies within `error` of the value it stands for. The pair
// carries about 106 bits through Knuth's TwoSum (The Art of Computer Programming, Vol. 2, §4.2.2) and Dekker's
// TwoProduct (T. J. Dekker, A floating-point technique for extending the available precision, Numer. Math. 18, 1971,
// https://doi.org/10.1007/BF01397083), and `error` stays zero while every operation is exact. A value outside the
// binary64 range has a NaN error, which decides no comparison.
internal class MeasuredReal private constructor(val hi: Double, val lo: Double, val error: Double) :
    Comparable<MeasuredReal> {
    val isDecided: Boolean get() = !error.isNaN()

    // The nearest binary64 number to the measured value.
    val value: Double get() = hi

    // An upper bound in binary64 on the value.
    val upper: Double get() = if (lo == 0.0 && error == 0.0) hi else (hi + (lo + error)).nextUp()

    // A lower bound in binary64 on the value.
    val lower: Double get() = -unaryMinus().upper

    fun isZero(): Boolean = hi == 0.0 && error == 0.0

    fun isOne(): Boolean = hi == 1.0 && lo == 0.0 && error == 0.0

    // The value itself when it was measured exactly, and its nearest binary64 number otherwise.
    fun fraction(): BigFraction? {
        val leading = BigFraction.ofDouble(hi) ?: return null
        return if (lo == 0.0 || error != 0.0) leading else BigFraction.ofDouble(lo)?.let { leading + it }
    }

    // The sign of the value, or null when `error` leaves it open.
    fun sign(): Int? = when {
        !isDecided -> null
        error == 0.0 -> measuredSign()
        abs(hi + lo) > error -> measuredSign()
        else -> null
    }

    // The sign of `hi + lo`, which a normalized pair reads from its leading part.
    fun measuredSign(): Int = if (hi > 0.0) 1 else if (hi < 0.0) -1 else 0

    // Whether the value is certainly at most zero.
    fun isAtMostZero(): Boolean = isDecided && hi + (lo + error) <= 0.0

    // Whether this miss is at most `slack`; null when its error leaves that open. A miss that equals the slack to the
    // resolution of the pair is covered, and a zero slack covers the residue of an equality.
    fun coveredBy(slack: MeasuredReal): Boolean? {
        val excess = this - slack
        return when {
            excess.isAtMostZero() -> true
            excess.sign() == 1 -> false
            excess.error <= if (slack.hi > 0.0) slack.hi * PAIR_RESOLUTION else MAX_RESIDUE -> true
            else -> null
        }
    }

    // Zero when the value lies within its error of zero and that error is only what rounding leaves of terms of size
    // `scale`. An equality of decimal terms measures as such a residue. Terms so large that their rounding could hide
    // a value of consequence keep their error.
    fun settled(scale: Double): MeasuredReal =
        if (error != 0.0 && abs(hi + lo) <= error && error <= minOf(scale * PAIR_RESOLUTION, MAX_RESIDUE)) ZERO
        else this

    operator fun unaryMinus(): MeasuredReal = MeasuredReal(-hi, -lo, error)

    fun magnitude(): MeasuredReal = if (hi < 0.0) -this else this

    operator fun plus(other: MeasuredReal): MeasuredReal = Sum().add(this).add(other).total()

    operator fun minus(other: MeasuredReal): MeasuredReal = plus(-other)

    operator fun times(other: MeasuredReal): MeasuredReal = Sum().addProduct(this, other).total()

    // `value * 2^exponent`.
    fun scaled(exponent: Int): MeasuredReal {
        var result = this
        var remaining = exponent
        while (remaining != 0) {
            val step = remaining.coerceIn(-SCALE_STEP, SCALE_STEP)
            result *= exact(powerOfTwo(step))
            remaining -= step
        }
        return result
    }

    // One Newton correction of the binary64 quotient; undecided when the value may be zero.
    fun reciprocal(): MeasuredReal {
        if (!isDecided || error > abs(hi) / 2.0 || hi == 0.0) return UNDECIDED
        val quotient = 1.0 / hi
        if (!quotient.isFinite()) return UNDECIDED
        val remainder = ONE - exact(quotient) * this
        return corrected(quotient, remainder.hi / hi, (abs(remainder.lo) + remainder.error) / abs(hi))
    }

    // One Newton correction of the binary64 root; the enclosure from zero when only the error reaches below zero.
    fun squareRoot(): MeasuredReal {
        if (hi == 0.0 && error == 0.0) return ZERO
        if (!isDecided || sign() == -1) return UNDECIDED
        if (hi - error <= 0.0) return within(0.0, sqrt(upper).nextUp())
        val root = sqrt(hi)
        val remainder = this - exact(root) * exact(root)
        val correction = remainder.hi / (2.0 * root)
        return corrected(root, correction, (abs(remainder.lo) + remainder.error + correction * correction) / root)
    }

    // `exp` by reduction to `|r| < 0.00136`, ten Taylor terms and repeated squaring; undecided outside the binary64
    // range or when the argument is too uncertain for the truncation bound.
    fun exponential(): MeasuredReal {
        if (isZero()) return ONE
        if (!isDecided || error > MAX_EXPONENT_ERROR || abs(hi) > MAX_EXPONENT) return UNDECIDED
        val doublings = (hi / LN2.hi).roundToInt()
        val reduced = (this - LN2 * exact(doublings.toDouble())).scaled(-EXPONENT_SQUARINGS)
        var sum = ONE
        for (degree in EXPONENT_TERMS downTo 1) sum = ONE + sum * reduced * INVERSES[degree]
        sum += within(-EXPONENT_TRUNCATION, EXPONENT_TRUNCATION)
        repeat(EXPONENT_SQUARINGS) { sum *= sum }
        return sum.scaled(doublings)
    }

    // One Newton correction of the binary64 logarithm, whose rest is `r - r^2 <= ln(1 + r) <= r` for `|r| <= 1/2`;
    // undecided when the value may not be positive.
    fun logarithm(): MeasuredReal {
        if (isOne()) return ZERO
        if (sign() != 1) return UNDECIDED
        val exponent = ((hi.toRawBits() ushr FRACTION_BITS).toInt() and EXPONENT_MASK) - EXPONENT_BIAS
        if (abs(exponent) > MAX_DIRECT_LOGARITHM) {
            return scaled(-exponent).logarithm() + LN2 * exact(exponent.toDouble())
        }
        val leading = exact(ln(hi))
        val rest = this * (-leading).exponential() - ONE
        val reach = rest.magnitude().upper
        if (!(reach <= MAX_LOGARITHM_REST)) return UNDECIDED
        return leading + rest - within(0.0, (reach * reach).nextUp())
    }

    // The measured order, which reads values closer than their error as they come out in binary64.
    override fun compareTo(other: MeasuredReal): Int = (this - other).measuredSign()

    // Accumulates measured terms without an object per term.
    class Sum {
        private var hi = 0.0
        private var lo = 0.0
        private var error = 0.0

        // The added magnitudes, which bound what cancellation can hide.
        var scale = 0.0
            private set

        fun add(term: MeasuredReal): Sum = add(term.hi, term.lo, term.error)

        fun addProduct(left: MeasuredReal, right: MeasuredReal): Sum = product(left, right, false)

        fun addProductMagnitude(left: MeasuredReal, right: MeasuredReal): Sum = product(left, right, true)

        fun addProduct(left: Double, right: MeasuredReal): Sum = productExact(left, right, false)

        fun addProductMagnitude(left: Double, right: MeasuredReal): Sum = productExact(left, right, true)

        fun total(): MeasuredReal =
            if (hi.isFinite() && error.isFinite()) MeasuredReal(hi, lo, error) else UNDECIDED

        // The total, read as zero when its terms cancel down to their rounding.
        fun settled(): MeasuredReal = total().settled(scale)

        private fun productExact(left: Double, right: MeasuredReal, magnitude: Boolean): Sum {
            var inherited = if (right.error != 0.0) widened(abs(left) * right.error + Double.MIN_VALUE) else 0.0
            if (left == 0.0 || right.hi == 0.0) return add(0.0, 0.0, inherited)
            val sign = if (magnitude && (left < 0.0) != (right.hi < 0.0)) -1.0 else 1.0
            val leading = left * right.hi
            var tail = productTail(left, right.hi, leading)
            if (tail.isNaN()) {
                tail = 0.0
                inherited += abs(leading) * UNIT_ROUNDOFF + Double.MIN_VALUE
            }
            if (right.lo == 0.0) return add(sign * leading, sign * tail, inherited)
            val first = left * right.lo
            inherited += widened(abs(first) * UNIT_ROUNDOFF + 3 * Double.MIN_VALUE)
            return add(sign * leading, sign * tail, inherited).add(sign * first, 0.0, 0.0)
        }

        private fun product(left: MeasuredReal, right: MeasuredReal, magnitude: Boolean): Sum {
            var inherited = 0.0
            if (left.error != 0.0 || right.error != 0.0) {
                inherited = widened(abs(left.hi) * right.error + abs(right.hi) * left.error +
                    left.error * right.error + Double.MIN_VALUE)
            }
            if (left.hi == 0.0 || right.hi == 0.0) return add(0.0, 0.0, inherited)
            val sign = if (magnitude && (left.hi < 0.0) != (right.hi < 0.0)) -1.0 else 1.0
            val leading = left.hi * right.hi
            var tail = productTail(left.hi, right.hi, leading)
            if (tail.isNaN()) {
                tail = 0.0
                inherited += abs(leading) * UNIT_ROUNDOFF + Double.MIN_VALUE
            }
            if (left.lo == 0.0 && right.lo == 0.0) return add(sign * leading, sign * tail, inherited)
            val first = left.hi * right.lo
            val second = left.lo * right.hi
            val third = left.lo * right.lo
            inherited += widened((abs(first) + abs(second) + abs(third)) * UNIT_ROUNDOFF + 3 * Double.MIN_VALUE)
            add(sign * leading, sign * tail, inherited)
            return add(sign * first, sign * second, 0.0).add(sign * third, 0.0, 0.0)
        }

        private fun add(high: Double, low: Double, inherited: Double): Sum {
            scale += abs(high)
            val leading = hi + high
            val leadingTail = sumTail(hi, high, leading)
            val trailing = lo + low
            val trailingTail = sumTail(lo, low, trailing)
            val carry = leadingTail + trailing
            val carryTail = sumTail(leadingTail, trailing, carry)
            val upper = leading + carry
            val upperTail = sumTail(leading, carry, upper)
            val rest = carryTail + trailingTail
            val restTail = sumTail(carryTail, trailingTail, rest)
            val lower = upperTail + rest
            val lowerTail = sumTail(upperTail, rest, lower)
            hi = upper + lower
            lo = sumTail(upper, lower, hi)
            val lost = abs(restTail) + abs(lowerTail) + inherited
            if (lost != 0.0) error = widened(error + lost)
            return this
        }
    }

    companion object {
        val ZERO = MeasuredReal(0.0, 0.0, 0.0)
        val ONE = MeasuredReal(1.0, 0.0, 0.0)

        // A value binary64 cannot hold or an operation outside its domain.
        val UNDECIDED = MeasuredReal(Double.NaN, 0.0, Double.NaN)

        fun exact(value: Double): MeasuredReal = if (value.isFinite()) MeasuredReal(value, 0.0, 0.0) else UNDECIDED

        // A value somewhere in `lower..upper`.
        fun within(lower: Double, upper: Double): MeasuredReal {
            if (!lower.isFinite() || !upper.isFinite() || lower > upper) return UNDECIDED
            if (lower == upper) return exact(lower)
            val middle = lower / 2.0 + upper / 2.0
            return MeasuredReal(middle, 0.0, maxOf(upper - middle, middle - lower).nextUp())
        }

        // Reads a source number, whose value is rational, into its nearest pair.
        fun of(value: BigFraction): MeasuredReal {
            val high = value.toDouble()
            val leading = BigFraction.ofDouble(high) ?: return UNDECIDED
            if (leading == value) return exact(high)
            val rest = value - leading
            val low = rest.toDouble()
            val error = if (BigFraction.ofDouble(low) == rest) 0.0 else abs(low) * UNIT_ROUNDOFF + Double.MIN_VALUE
            return MeasuredReal(high, low, error)
        }

        private fun corrected(leading: Double, correction: Double, neglected: Double): MeasuredReal {
            if (correction == 0.0 && neglected == 0.0) return exact(leading)
            val error = widened(abs(correction) * CORRECTION_ROUNDING + 2.0 * neglected + Double.MIN_VALUE)
            return Sum().add(MeasuredReal(leading, 0.0, 0.0)).add(MeasuredReal(correction, 0.0, error)).total()
        }

        private fun sumTail(a: Double, b: Double, sum: Double): Double {
            val virtual = sum - a
            return (a - (sum - virtual)) + (b - virtual)
        }

        // The exact rounding error of `product = a * b`, or NaN where the split overflows or the error underflows.
        private fun productTail(a: Double, b: Double, product: Double): Double {
            if (abs(product) < TINY_PRODUCT) return Double.NaN
            val aScaled = VELTKAMP_SPLIT * a
            val bScaled = VELTKAMP_SPLIT * b
            val aHigh = aScaled - (aScaled - a)
            val bHigh = bScaled - (bScaled - b)
            val aLow = a - aHigh
            val bLow = b - bHigh
            return ((aHigh * bHigh - product) + aHigh * bLow + aLow * bHigh) + aLow * bLow
        }

        // Covers the few roundings made while adding the nonnegative parts of an error.
        private fun widened(error: Double): Double = error * (1.0 + ERROR_ROUNDING)

        private fun powerOfTwo(exponent: Int): Double =
            Double.fromBits((exponent + EXPONENT_BIAS).toLong() shl FRACTION_BITS)

        private const val EXPONENT_TERMS = 10
        private const val EXPONENT_SQUARINGS = 8
        private const val EXPONENT_TRUNCATION = 1e-38
        private const val MAX_EXPONENT = 700.0
        private const val MAX_EXPONENT_ERROR = 1e-6
        private const val MAX_LOGARITHM_REST = 0.5
        private const val MAX_DIRECT_LOGARITHM = 100

        // ln 2, whose next binary64 part is below 5.8e-34.
        private val LN2 = MeasuredReal(0.6931471805599453, 2.3190468138462996E-17, 5.8E-34)
        private val INVERSES = List(EXPONENT_TERMS + 1) { degree ->
            if (degree == 0) ONE else exact(degree.toDouble()).reciprocal()
        }

        private const val ERROR_ROUNDING = 1.7763568394002505E-15 // 2^-49
        private const val CORRECTION_ROUNDING = 8.0 * UNIT_ROUNDOFF
        private const val TINY_PRODUCT = 1e-250
        private const val PAIR_RESOLUTION = 8.271806125530277E-25 // 2^-80
        private const val MAX_RESIDUE = 1e-20
        private const val EXPONENT_BIAS = 1023
        private const val EXPONENT_MASK = 0x7ff
        private const val FRACTION_BITS = 52
        private const val SCALE_STEP = 1000
    }
}
