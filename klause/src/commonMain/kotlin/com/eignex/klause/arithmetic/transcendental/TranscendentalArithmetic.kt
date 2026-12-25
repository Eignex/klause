package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.util.ArithmeticExecution
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.powerBySquaring
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.shl
import com.eignex.util.numbers.shr

// Scalar bit width above which transcendental operations flush a cancellation checkpoint and charge word work.
internal const val TRANSCENDENTAL_CHECKPOINT_BITS: Int = 4096

internal class TranscendentalInterrupted : RuntimeException()
internal class TranscendentalResourceLimit : RuntimeException()

internal class TranscendentalArithmetic(
    cancellation: ExecutionControl = ExecutionControl.Never,
    // Uncapped by default; caller work budget bounds wide values while explicit callers may still set a bit cap.
    private val maximumBits: Int? = null,
    private val maximumWork: Long? = null,
    private val compactArctangentEnclosure: Boolean = false,
) {
    val execution = ArithmeticExecution(cancellation) { throw TranscendentalInterrupted() }
    var work: Long = 0
        private set

    init {
        require((maximumBits == null || maximumBits > 0) && (maximumWork == null || maximumWork >= 0))
    }

    fun step() {
        execution.step {
            if ((maximumWork != null && work >= maximumWork) || work == Long.MAX_VALUE) {
                throw TranscendentalResourceLimit()
            }
            work++
        }
    }

    private fun bits(value: BigFraction): Long = value.maxBitLength().toLong()

    private fun admitBits(bits: Long) {
        if (bits <= TRANSCENDENTAL_CHECKPOINT_BITS) return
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
            if (admitted < chunk) throw TranscendentalResourceLimit()
            remaining -= chunk.toLong()
        }
    }

    private fun prepare(left: BigFraction, right: BigFraction) {
        step()
        // Cross products are bounded before allocation, even when later cancellation would reduce them.
        val productBits = bits(left) + bits(right) + 1
        if (productBits > Int.MAX_VALUE || (maximumBits != null && productBits > maximumBits)) {
            throw TranscendentalResourceLimit()
        }
        if (productBits > TRANSCENDENTAL_CHECKPOINT_BITS) {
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
        if (shift >= bitLimit || shift <= -bitLimit) throw TranscendentalResourceLimit()
        admitBits(if (shift < 0L) -shift else shift)
        return@operation if (shift >= 0L) BigFraction.of(BIG_ONE shl shift.toInt(), BIG_ONE)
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

    fun exp(
        value: RationalEnclosure,
        terms: Int,
        outwardRound: ((RationalEnclosure) -> RationalEnclosure)? = null,
    ): RationalEnclosure = execution.operation {
        val lower = expPoint(value.lower, terms, outwardRound)
        RationalEnclosure(lower.lower, expPoint(value.upper, terms, outwardRound).upper)
    }

    private fun expPoint(
        value: BigFraction,
        terms: Int,
        outwardRound: ((RationalEnclosure) -> RationalEnclosure)?,
    ): RationalEnclosure {
        validateTerms(terms)
        if (value.isZero) return RationalEnclosure.point(BigFraction.ONE)
        if (value.signum() < 0) return reciprocal(expPoint(value.negated(), terms, outwardRound))
        var reduced = value
        var squarings = 0
        val half = divide(BigFraction.ONE, q(2))
        while (reduced > half) {
            reduced = divide(reduced, q(2))
            if (squarings == Int.MAX_VALUE) throw TranscendentalResourceLimit()
            squarings++
        }
        var term = BigFraction.ONE
        var sum = term
        for (index in 1..terms) {
            term = divide(multiply(term, reduced), q(index.toLong()))
            sum = add(sum, term)
        }
        val next = divide(multiply(term, reduced), q(terms.toLong() + 1))
        // For r in [0, 1/2], the ratio after the first omitted term decreases from r/(n+2),
        // so the geometric tail bounds the positive exponential remainder.
        val ratio = divide(reduced, q(terms.toLong() + 2))
        val tail = divide(next, add(BigFraction.ONE, ratio.negated()))
        var result = RationalEnclosure(sum, add(sum, tail))
        repeat(squarings) {
            // Range reduction can otherwise double the denominator width at each squaring.
            val base = outwardRound?.invoke(result) ?: result
            result = multiply(base, base)
        }
        return result
    }

    fun logistic(
        value: RationalEnclosure,
        terms: Int,
        outwardRound: ((RationalEnclosure) -> RationalEnclosure)? = null,
    ): RationalEnclosure = execution.operation {
        fun at(point: BigFraction): RationalEnclosure {
            val negative = point.signum() < 0
            val decay = expPoint(if (negative) point else point.negated(), terms, outwardRound)
            val one = RationalEnclosure.point(BigFraction.ONE)
            val positive = reciprocal(add(one, decay))
            return if (negative) add(one, negate(positive)) else positive
        }
        val lower = at(value.lower)
        if (value.isPoint) lower else RationalEnclosure(lower.lower, at(value.upper).upper)
    }

    fun log(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        validateTerms(terms)
        require(value.lower.signum() > 0) { "log enclosure requires positive arguments" }
        return@operation RationalEnclosure(logPoint(value.lower, terms).lower, logPoint(value.upper, terms).upper)
    }

    private fun logPoint(value: BigFraction, terms: Int): RationalEnclosure {
        if (value == BigFraction.ONE) return RationalEnclosure.point(BigFraction.ZERO)
        if (value < BigFraction.ONE) return negate(logPoint(divide(BigFraction.ONE, value), terms))
        var reduced = value
        var scale = 0L
        while (reduced >= q(2)) {
            reduced = divide(reduced, q(2))
            if (scale == Long.MAX_VALUE) throw TranscendentalResourceLimit()
            scale++
        }
        val base = logReduced(reduced, terms)
        if (scale == 0L) return base
        return add(base, multiply(logReduced(q(2), terms), RationalEnclosure.point(q(scale))))
    }

    private fun logReduced(value: BigFraction, terms: Int): RationalEnclosure {
        val z = divide(add(value, BigFraction.MINUS_ONE), add(value, BigFraction.ONE))
        val square = multiply(z, z)
        var power = z
        var sum = BigFraction.ZERO
        for (index in 0 until terms) {
            sum = add(sum, divide(power, q(2L * index + 1)))
            power = multiply(power, square)
        }
        // For z = (r - 1)/(r + 1), the remaining numerators form a geometric series
        // in z^2; replacing their increasing odd denominators by 2*n+1 bounds the tail.
        val tail = divide(multiply(q(2), power),
            multiply(q(2L * terms + 1), add(BigFraction.ONE, square.negated())))
        val lower = multiply(q(2), sum)
        return RationalEnclosure(lower, add(lower, tail))
    }

    fun pi(terms: Int): RationalEnclosure = execution.operation {
        validateTerms(terms)
        // atan(1/2) + atan(1/3) = pi/4: tangent addition gives 1 and both angles lie in (0, pi/4).
        return@operation multiply(add(atanUnit(divide(BigFraction.ONE, q(2)), terms),
            atanUnit(divide(BigFraction.ONE, q(3)), terms)), RationalEnclosure.point(q(4)))
    }

    fun atan(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        validateTerms(terms)
        val lower = atanPoint(value.lower, terms)
        if (value.isPoint) lower else RationalEnclosure(lower.lower, atanPoint(value.upper, terms).upper)
    }

    private fun atanPoint(value: BigFraction, terms: Int): RationalEnclosure {
        if (value.isZero) return RationalEnclosure.point(value)
        if (value.signum() < 0) return negate(atanPoint(value.negated(), terms))
        if (value <= divide(BigFraction.ONE, q(2))) return atanUnit(value, terms)
        if (value > BigFraction.ONE) {
            val halfPi = multiply(pi(terms), RationalEnclosure.point(divide(BigFraction.ONE, q(2))))
            return add(halfPi, negate(atanPoint(divide(BigFraction.ONE, value), terms)))
        }
        val quarterPi = multiply(pi(terms), RationalEnclosure.point(divide(BigFraction.ONE, q(4))))
        val reduced = divide(add(BigFraction.ONE, value.negated()), add(BigFraction.ONE, value))
        return add(quarterPi, negate(atanUnit(reduced, terms)))
    }

    fun asin(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        validateTerms(terms)
        require(value.lower >= BigFraction.MINUS_ONE && value.upper <= BigFraction.ONE)
        val lower = asinPoint(value.lower, terms)
        if (value.isPoint) lower else RationalEnclosure(lower.lower, asinPoint(value.upper, terms).upper)
    }

    fun acos(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        if (value.isPoint && value.lower == BigFraction.ONE) {
            validateTerms(terms)
            return@operation RationalEnclosure.point(BigFraction.ZERO)
        }
        val inverseSine = asin(value, terms)
        val halfPi = multiply(pi(terms), RationalEnclosure.point(divide(BigFraction.ONE, q(2))))
        val result = add(halfPi, negate(inverseSine))
        val upper = minimum(add(halfPi.upper, halfPi.upper), result.upper)
        RationalEnclosure(maximum(BigFraction.ZERO, result.lower), upper)
    }

    private fun asinPoint(value: BigFraction, terms: Int): RationalEnclosure {
        if (value.isZero) return RationalEnclosure.point(value)
        if (value.signum() < 0) return negate(asinPoint(value.negated(), terms))
        val root = unitSquareRoot(add(BigFraction.ONE, multiply(value, value).negated()), terms)
        // The half-angle quotient is defined across the full principal domain, including the endpoints.
        val halfAngleTangent = RationalEnclosure(divide(value, add(BigFraction.ONE, root.upper)),
            divide(value, add(BigFraction.ONE, root.lower)))
        return multiply(atan(halfAngleTangent, terms), RationalEnclosure.point(q(2)))
    }

    private fun unitSquareRoot(value: BigFraction, terms: Int): RationalEnclosure {
        if (value.isZero || value == BigFraction.ONE) return RationalEnclosure.point(value)
        var lower = BigFraction.ZERO
        var upper = BigFraction.ONE
        repeat(2 * terms) {
            val middle = divide(add(lower, upper), q(2))
            val square = multiply(middle, middle)
            when {
                square < value -> lower = middle
                square > value -> upper = middle
                else -> return RationalEnclosure.point(middle)
            }
        }
        return RationalEnclosure(lower, upper)
    }

    private fun atanUnit(value: BigFraction, terms: Int): RationalEnclosure {
        val square = multiply(value, value)
        if (compactArctangentEnclosure && !value.isZero) {
            val exponentGap = value.denominatorBitLength().toLong() - value.numeratorBitLength()
            if (exponentGap > 2L * terms + 1) {
                // Integrating t²/(1+t²) on [0,value] bounds the cubic correction between value³/4 and value³/3.
                val cube = multiply(value, square)
                return RationalEnclosure(add(value, divide(cube, q(3)).negated()),
                    add(value, divide(cube, q(4)).negated()))
            }
        }
        var power = value
        var sum = BigFraction.ZERO
        for (index in 0 until terms) {
            val term = divide(power, q(2L * index + 1))
            sum = add(sum, if (index and 1 == 0) term else term.negated())
            power = multiply(power, square)
        }
        val next = divide(power, q(2L * terms + 1))
        return if (terms and 1 == 0) RationalEnclosure(sum, add(sum, next))
        else RationalEnclosure(add(sum, next.negated()), sum)
    }

    fun sin(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        trig(value, terms, cosine = false)
    }
    fun cos(value: RationalEnclosure, terms: Int): RationalEnclosure = execution.operation {
        trig(value, terms, cosine = true)
    }

    private fun trig(value: RationalEnclosure, terms: Int, cosine: Boolean): RationalEnclosure {
        validateTerms(terms)
        if (value.isPoint && value.lower.isZero) {
            return RationalEnclosure.point(if (cosine) BigFraction.ONE else BigFraction.ZERO)
        }
        val center = divide(add(value.lower, value.upper), q(2))
        val radius = divide(add(value.upper, value.lower.negated()), q(2))
        if (radius >= BigFraction.ONE) return RationalEnclosure.UNIT
        val magBits = (center.numeratorBitLength() - center.denominatorBitLength()).coerceAtLeast(0)
        val gridBitsLong = maxOf(48L, 2L * terms + 16L).let { target ->
            maximumBits?.let { minOf(target, (it.toLong() / (4L * terms + 8L)).coerceAtLeast(32L)) } ?: target
        }
        if (gridBitsLong >= Int.MAX_VALUE) throw TranscendentalResourceLimit()
        val gridBits = gridBitsLong.toInt()
        val piBounds = if (magBits > 12) dyadicPi(magBits.toLong() + gridBitsLong) else pi(terms)
        val period = multiply(piBounds, RationalEnclosure.point(q(2)))
        val periodCenter = divide(add(period.lower, period.upper), q(2))
        val quotient = add(divide(center, periodCenter), divide(BigFraction.MINUS_ONE, q(2))).ceil()
        val turns = RationalEnclosure.point(quotient)
        // The integer turn count is exact, but pi is enclosed; retain that uncertainty in the reduced argument.
        val reduced = add(RationalEnclosure.point(center), negate(multiply(period, turns)))
        val rawArg = divide(add(reduced.lower, reduced.upper), q(2))
        var error = add(radius, divide(add(reduced.upper, reduced.lower.negated()), q(2)))
        if (error >= BigFraction.ONE) return RationalEnclosure.UNIT
        val argument = if (magBits > 12) {
            admitBits(gridBitsLong)
            val gridDen = BIG_ONE shl gridBits
            val scaled = multiply(rawArg, BigFraction.of(gridDen, BIG_ONE))
            val roundedInt = add(scaled, divide(BigFraction.ONE, q(2))).floorInteger()
            val compact = BigFraction.of(roundedInt, gridDen)
            val diff = add(rawArg, compact.negated())
            error = add(error, if (diff.signum() < 0) diff.negated() else diff)
            compact
        } else {
            rawArg
        }
        if (error >= BigFraction.ONE) return RationalEnclosure.UNIT
        val polynomial = trigTaylor(argument, terms, cosine)
        val lower = maximum(BigFraction.MINUS_ONE, add(polynomial.lower, error.negated()))
        val upper = minimum(BigFraction.ONE, add(polynomial.upper, error))
        return RationalEnclosure(lower, upper)
    }

    private fun dyadicPi(precisionBits: Long): RationalEnclosure {
        val guardBitsLong = precisionBits + 64L
        if (guardBitsLong >= Int.MAX_VALUE || (maximumBits != null && guardBitsLong > maximumBits / 2)) {
            throw TranscendentalResourceLimit()
        }
        val guardBits = guardBitsLong.toInt()
        val precision = precisionBits.toInt()
        admitBits(guardBitsLong)
        val (piLo, piHi) = machinPi(guardBits) {
            step()
            admitBits(guardBitsLong)
        }
        val drop = guardBits - precision
        val loInt = piLo shr drop
        val hiInt = (piHi + (BIG_ONE shl drop) - BIG_ONE) shr drop
        val denom = BIG_ONE shl precision
        return RationalEnclosure(BigFraction.of(loInt, denom), BigFraction.of(hiInt, denom))
    }

    private fun trigTaylor(value: BigFraction, terms: Int, cosine: Boolean): RationalEnclosure {
        var term = BigFraction.ONE
        var sum = if (cosine) term else BigFraction.ZERO
        // The degree is bounded by validateTerms before this multiplication.
        val degree = 2 * terms
        for (index in 1..degree) {
            term = divide(multiply(term, value), q(index.toLong()))
            if ((index and 1 == 0) == cosine) {
                val negative = if (cosine) index % 4 == 2 else index % 4 == 3
                sum = add(sum, if (negative) term.negated() else term)
            }
        }
        val next = divide(multiply(term, value), q(degree.toLong() + 1))
        val error = if (next.signum() < 0) next.negated() else next
        return RationalEnclosure(add(sum, error.negated()), add(sum, error))
    }

    private fun validateTerms(terms: Int) {
        require(terms > 0)
        step()
        if (terms > (Int.MAX_VALUE - 1) / 2) throw TranscendentalResourceLimit()
    }

    private fun q(value: Long): BigFraction = BigFraction.ofLong(value)

    private fun minimum(a: BigFraction, b: BigFraction): BigFraction = if (a <= b) a else b
    private fun maximum(a: BigFraction, b: BigFraction): BigFraction = if (a >= b) a else b
}
