package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.resumeArithmetic
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.abs
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.div
import com.eignex.util.numbers.gcd
import com.eignex.util.numbers.isZero
import com.eignex.util.numbers.magnitudeBitLength
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal class RationalPolynomial(coefficients: List<BigFraction>) {
    private val captured = capture(coefficients)
    val coefficients: List<BigFraction> get() = if (captured is SparseCoefficients<*>) captured else captured.toList()
    val degree: Int get() = captured.lastIndex
    val isZero: Boolean get() = captured.isEmpty()
    val sparse: Boolean get() = captured is SparseCoefficients<*>
    operator fun get(degree: Int): BigFraction = captured.getOrElse(degree) { BigFraction.ZERO }

    fun forEachCoefficient(action: (Int, BigFraction) -> Unit) = captured.forEachStored(action)

    override fun equals(other: Any?): Boolean {
        if (this === other) return true
        if (other !is RationalPolynomial || degree != other.degree) return false
        if (!sparse && !other.sparse) return captured == other.captured
        var firstCount = 0
        var secondCount = 0
        var equal = true
        forEachCoefficient { degree, value ->
            if (!value.isZero) firstCount++
            if (value != other[degree]) equal = false
        }
        other.forEachCoefficient { _, value -> if (!value.isZero) secondCount++ }
        return equal && firstCount == secondCount
    }

    override fun hashCode(): Int {
        var hash = 1
        forEachCoefficient { degree, value -> if (!value.isZero) hash = 31 * (31 * hash + degree) + value.hashCode() }
        return hash
    }

    companion object {
        val ZERO = RationalPolynomial(emptyList())
        val ONE = RationalPolynomial(listOf(BigFraction.ONE))
        val X = RationalPolynomial(listOf(BigFraction.ZERO, BigFraction.ONE))
        fun of(vararg coefficients: Long): RationalPolynomial =
            RationalPolynomial(coefficients.map(BigFraction::ofLong))

        @Suppress("UNCHECKED_CAST")
        private fun capture(coefficients: List<BigFraction>): List<BigFraction> {
            val sparse = coefficients as? SparseCoefficients<BigFraction>
            return sparse?.trimTo(sparse.storedDegree + 1) ?: coefficients.dropLastWhile { it.isZero }
        }
    }
}

internal data class RationalInterval(val lower: BigFraction, val upper: BigFraction) {
    init {
        require(lower <= upper)
    }
    val isPoint: Boolean get() = lower == upper
}

internal data class SquareFreeFactor(val polynomial: RationalPolynomial, val multiplicity: Int)

internal class RationalPolynomialArithmetic(val arithmetic: PolynomialArithmetic = PolynomialArithmetic()) {
    fun add(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial = arithmetic.execution.operation {
        val degree = maxOf(left.degree, right.degree)
        if (left.sparse || right.sparse) {
            val terms = copyTerms(left)
            right.forEachCoefficient { index, coefficient -> accumulate(terms, index, coefficient) }
            return@operation fromTerms(terms)
        }
        return@operation RationalPolynomial(
            List(arithmetic.denseSize(degree)) {
                arithmetic.step(left[it], right[it])
                left[it] + right[it]
            },
        )
    }

    fun scale(value: RationalPolynomial, coefficient: BigFraction): RationalPolynomial =
        arithmetic.execution.operation {
            arithmetic.step()
            if (value.sparse) {
                val terms = MutableIntObjectMap<BigFraction>()
                value.forEachCoefficient { degree, term ->
                    arithmetic.step(term, coefficient)
                    val scaled = term * coefficient
                    if (!scaled.isZero) terms.put(degree, scaled)
                }
                return@operation fromTerms(terms)
            }
            return@operation RationalPolynomial(value.coefficients.map {
                arithmetic.step(it, coefficient)
                it * coefficient
            })
        }

    fun reverse(value: RationalPolynomial): RationalPolynomial = arithmetic.execution.operation {
        if (!value.sparse) return@operation RationalPolynomial(value.coefficients.asReversed())
        val terms = MutableIntObjectMap<BigFraction>()
        value.forEachCoefficient { degree, coefficient ->
            arithmetic.step()
            terms.put(value.degree - degree, coefficient)
        }
        return@operation fromTerms(terms)
    }

    fun compose(
        value: RationalPolynomial,
        replacement: RationalPolynomial,
        modulus: RationalPolynomial? = null,
    ): RationalPolynomial = arithmetic.execution.operation {
        fun reduce(polynomial: RationalPolynomial) =
            if (modulus == null) polynomial else divide(polynomial, modulus).second
        fun multiplyReduced(left: RationalPolynomial, right: RationalPolynomial) = reduce(multiply(left, right))

        val coefficients = value.coefficients
        if (coefficients !is SparseCoefficients<*>) {
            var result = RationalPolynomial.ZERO
            for (coefficient in coefficients.asReversed()) {
                arithmetic.step()
                result = reduce(add(multiply(result, replacement), RationalPolynomial(listOf(coefficient))))
            }
            return@operation result
        }
        fun power(exponent: Int): RationalPolynomial {
            if (replacement.degree <= 1 && replacement[0].isZero) {
                arithmetic.admitRationalPower(replacement[1], exponent)
            }
            var result = RationalPolynomial.ONE
            var base = replacement
            var remaining = exponent
            while (remaining != 0) {
                arithmetic.step()
                if (remaining and 1 != 0) result = multiplyReduced(result, base)
                remaining = remaining ushr 1
                if (remaining != 0) base = multiplyReduced(base, base)
            }
            return result
        }
        var degree = value.degree
        var result = RationalPolynomial(listOf(value[degree]))
        for (index in coefficients.storedCount - 2 downTo 0) {
            val next = coefficients.degreeAt(index)
            result = reduce(add(multiplyReduced(result, power(degree - next)), RationalPolynomial(listOf(value[next]))))
            degree = next
        }
        return@operation multiplyReduced(result, power(degree))
    }

    fun multiply(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial =
        arithmetic.execution.operation {
            arithmetic.step()
            if (left.isZero || right.isZero) return@operation RationalPolynomial.ZERO
            if (left.degree > Int.MAX_VALUE - right.degree) {
                throw PolynomialResourceLimit(PolynomialResource.DEGREE_OVERFLOW)
            }
            val degree = left.degree + right.degree
            if (left.sparse || right.sparse || degree >= DENSE_COEFFICIENT_SLOTS) {
                val terms = MutableIntObjectMap<BigFraction>()
                left.forEachCoefficient { i, a ->
                    if (!a.isZero) right.forEachCoefficient { j, b ->
                        arithmetic.step(a, b)
                        accumulate(terms, i + j, a * b)
                    }
                }
                return@operation fromTerms(terms)
            }
            val result = MutableList(arithmetic.denseSize(degree)) { BigFraction.ZERO }
            for (i in 0..left.degree) {
                for (j in 0..right.degree) {
                    arithmetic.step(left[i], right[j])
                    result[i + j] = result[i + j] + left[i] * right[j]
                }
            }
            return@operation RationalPolynomial(result)
        }

    fun derivative(value: RationalPolynomial): RationalPolynomial = arithmetic.execution.operation {
        arithmetic.step()
        if (value.sparse) {
            val terms = MutableIntObjectMap<BigFraction>()
            value.forEachCoefficient { degree, coefficient ->
                arithmetic.step(coefficient)
                if (degree != 0) terms.put(degree - 1, coefficient * BigFraction.ofLong(degree.toLong()))
            }
            return@operation fromTerms(terms)
        }
        arithmetic.denseSize((value.degree - 1).coerceAtLeast(-1))
        return@operation RationalPolynomial((1..value.degree).map {
            arithmetic.step(value[it])
            value[it] * BigFraction.ofLong(it.toLong())
        })
    }

    fun evaluate(value: RationalPolynomial, at: BigFraction): BigFraction = arithmetic.execution.operation {
        arithmetic.step()
        if (value.degree <= 0 || at.isZero) return@operation value[0]
        val coefficients = value.coefficients
        if (coefficients is SparseCoefficients<*>) return@operation evaluateSparse(coefficients, at)
        var denominator = BIG_ONE
        for (coefficient in coefficients) {
            arithmetic.step(coefficient)
            if (arithmetic.execution.batching && denominator.magnitudeBitLength() > 4096) arithmetic.checkpoint()
            denominator = denominator / denominator.gcd(coefficient.den) * coefficient.den
        }
        var numerator = BIG_ZERO
        var pointDenominator = BIG_ONE
        for (index in coefficients.indices.reversed()) {
            arithmetic.step()
            if (arithmetic.execution.batching && numerator.magnitudeBitLength() > 4096) arithmetic.checkpoint()
            val coefficient = coefficients[index]
            numerator = numerator * at.num + coefficient.num * (denominator / coefficient.den) * pointDenominator
            if (index > 0) pointDenominator *= at.den
        }
        val result = BigFraction.of(numerator, denominator * pointDenominator)
        arithmetic.step()
        return@operation result
    }

    fun divide(left: RationalPolynomial, right: RationalPolynomial): Pair<RationalPolynomial, RationalPolynomial> =
        arithmetic.execution.operation {
            require(!right.isZero)
            arithmetic.step()
            if (left.sparse || right.sparse) return@operation prepareSparseDivision(left, right).complete()
            val division = DenseDivision(left, right)
            while (!division.finished) division.reduce()
            return@operation division.result()
        }

    fun prepareDivision(
        left: RationalPolynomial,
        right: RationalPolynomial,
    ): Iterator<Pair<RationalPolynomial, RationalPolynomial>?> = arithmetic.execution.iterator(sequence {
        require(!right.isZero)
        arithmetic.step()
        if (left.sparse || right.sparse) {
            yield(resumeArithmetic(prepareSparseDivision(left, right)))
            return@sequence
        }
        val division = DenseDivision(left, right)
        var reductions = 0
        while (!division.finished) {
            division.reduce()
            if (++reductions == ROOT_PREPARATION_BATCH) {
                reductions = 0
                yield(null)
            }
        }
        yield(division.result())
    }.iterator())

    private inner class DenseDivision(left: RationalPolynomial, private val right: RationalPolynomial) {
        private val quotient = MutableList(arithmetic.denseSize((left.degree - right.degree).coerceAtLeast(-1))) {
            BigFraction.ZERO
        }
        private val terms = left.coefficients.toMutableList()
        private var remDegree = left.degree
        private val rightLeadInverse = right[right.degree].reciprocal()
        val finished: Boolean get() = remDegree < right.degree

        fun reduce() {
            arithmetic.step()
            val shift = remDegree - right.degree
            val coefficient = terms[remDegree] * rightLeadInverse
            quotient[shift] = coefficient
            terms[remDegree] = BigFraction.ZERO
            for (i in 0 until right.degree) {
                val rhs = right[i]
                arithmetic.step(coefficient, rhs)
                if (!rhs.isZero) terms[shift + i] = terms[shift + i] - coefficient * rhs
            }
            while (remDegree >= 0 && terms[remDegree].isZero) remDegree--
        }

        fun result(): Pair<RationalPolynomial, RationalPolynomial> {
            val remainder = if (remDegree < 0) emptyList() else terms.subList(0, remDegree + 1)
            return RationalPolynomial(quotient) to RationalPolynomial(remainder)
        }
    }

    private fun copyTerms(value: RationalPolynomial): MutableIntObjectMap<BigFraction> {
        val terms = MutableIntObjectMap<BigFraction>()
        value.forEachCoefficient { degree, coefficient ->
            arithmetic.step()
            if (!coefficient.isZero) terms.put(degree, coefficient)
        }
        return terms
    }

    private fun accumulate(terms: MutableIntObjectMap<BigFraction>, degree: Int, coefficient: BigFraction) {
        arithmetic.step()
        if (coefficient.isZero) return
        val total = (terms[degree] ?: BigFraction.ZERO) + coefficient
        if (total.isZero) terms.remove(degree) else terms.put(degree, total)
    }

    private fun degree(terms: MutableIntObjectMap<BigFraction>): Int {
        var highest = -1
        terms.forEach { degree, _ ->
            arithmetic.step()
            highest = maxOf(highest, degree)
        }
        return highest
    }

    private fun fromTerms(terms: MutableIntObjectMap<BigFraction>): RationalPolynomial {
        val degree = degree(terms)
        if (degree < 0) return RationalPolynomial.ZERO
        if (degree == Int.MAX_VALUE) throw PolynomialResourceLimit(PolynomialResource.DENSE_COEFFICIENTS)
        return RationalPolynomial(SparseCoefficients(degree + 1, BigFraction.ZERO, terms))
    }

    private fun prepareSparseDivision(left: RationalPolynomial, right: RationalPolynomial):
        Iterator<Pair<RationalPolynomial, RationalPolynomial>?> = arithmetic.execution.iterator(sequence {
        if (left.degree < right.degree) {
            yield(RationalPolynomial.ZERO to left)
            return@sequence
        }
        if (right.degree == 0) {
            yield(scale(left, right[0].reciprocal()) to RationalPolynomial.ZERO)
            return@sequence
        }
        val remaining = copyTerms(left)
        val quotient = MutableIntObjectMap<BigFraction>()
        val inverse = right[right.degree].reciprocal()
        var lead = left.degree
        var reductions = 0
        while (lead >= right.degree) {
            arithmetic.step()
            val coefficient = checkNotNull(remaining[lead]) * inverse
            val shift = lead - right.degree
            quotient.put(shift, coefficient)
            right.forEachCoefficient { degree, value ->
                arithmetic.step(coefficient, value)
                accumulate(remaining, shift + degree, (coefficient * value).negated())
            }
            lead = degree(remaining)
            if (++reductions == ROOT_PREPARATION_BATCH) {
                reductions = 0
                yield(null)
            }
        }
        yield(fromTerms(quotient) to fromTerms(remaining))
    }.iterator())

    private suspend fun <T : Any> SequenceScope<T?>.remainder(
        dividend: RationalPolynomial,
        divisor: RationalPolynomial,
    ): RationalPolynomial = resumeArithmetic(prepareDivision(dividend, divisor)).second

    private fun evaluateSparse(coefficients: List<BigFraction>, at: BigFraction): BigFraction {
        check(coefficients is SparseCoefficients<*>)
        var degree = coefficients.lastIndex
        var value = coefficients[degree]
        for (position in coefficients.storedCount - 2 downTo 0) {
            val next = coefficients.degreeAt(position)
            val scaled = if (value.isZero) value else value * power(at, degree - next)
            arithmetic.step(scaled, coefficients[next])
            value = scaled + coefficients[next]
            degree = next
        }
        return if (value.isZero) value else value * power(at, degree)
    }

    private fun power(at: BigFraction, exponent: Int): BigFraction {
        arithmetic.admitRationalPower(at, exponent)
        var result = BigFraction.ONE
        var base = at
        var remaining = exponent
        while (remaining != 0) {
            if (remaining and 1 != 0) {
                arithmetic.step(result, base)
                result *= base
            }
            remaining = remaining ushr 1
            if (remaining != 0) {
                arithmetic.step(base, base)
                base *= base
            }
        }
        return result
    }

    fun divideExact(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial =
        arithmetic.execution.operation {
            val (quotient, remainder) = divide(left, right)
            require(remainder.isZero) { "nonexact polynomial division" }
            return@operation quotient
        }

    fun monic(value: RationalPolynomial): RationalPolynomial = arithmetic.execution.operation {
        arithmetic.step()
        return@operation if (value.isZero) value else scale(value, value[value.degree].reciprocal())
    }

    fun gcd(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial = arithmetic.execution.operation {
        arithmetic.step()
        if (!left.sparse && !right.sparse) {
            if (left.isZero) return@operation monic(right)
            if (right.isZero) return@operation monic(left)
            var a = primitiveIntegers(left)
            var b = primitiveIntegers(right)
            while (b.isNotEmpty()) {
                arithmetic.step()
                val remainder = primitivePseudoRemainder(a, b)
                a = b
                b = remainder
            }
            return@operation monic(fromIntegers(a))
        }
        var a = left
        var b = right
        while (!b.isZero) {
            arithmetic.step()
            val remainder = divide(a, b).second
            a = b
            b = remainder
        }
        return@operation monic(a)
    }

    fun squareFree(value: RationalPolynomial): RationalPolynomial =
        if (value.degree <= 0) monic(value) else monic(divideExact(value, gcd(value, derivative(value))))

    fun squareFreeFactors(value: RationalPolynomial): List<SquareFreeFactor> = arithmetic.execution.operation {
        arithmetic.step()
        if (value.degree <= 0) return@operation emptyList()
        var common = gcd(value, derivative(value))
        var remaining = divideExact(monic(value), common)
        var multiplicity = 1
        val result = mutableListOf<SquareFreeFactor>()
        while (remaining.degree > 0) {
            arithmetic.step()
            val shared = gcd(remaining, common)
            val factor = divideExact(remaining, shared)
            if (factor.degree > 0) result.add(SquareFreeFactor(factor, multiplicity))
            remaining = shared
            common = divideExact(common, shared)
            multiplicity++
        }
        return@operation result
    }

    fun sturm(value: RationalPolynomial): List<RationalPolynomial> = arithmetic.execution.operation {
        require(value.degree > 0)
        val base = squareFree(value)
        if (!base.sparse) {
            val first = primitiveIntegers(base)
            val second = primitiveIntegerDerivative(first)
            val result = mutableListOf(fromIntegers(first), fromIntegers(second))
            var prev = first
            var curr = second
            while (curr.size > 1) {
                arithmetic.step()
                val remainder = primitivePseudoRemainder(prev, curr)
                if (remainder.isEmpty()) break
                val negated = Array(remainder.size) { -remainder[it] }
                result.add(fromIntegers(negated))
                prev = curr
                curr = negated
            }
            return@operation result
        }
        val result = mutableListOf(base)
        result.add(derivative(result[0]))
        while (!result.last().isZero) {
            arithmetic.step()
            val remainder = divide(result[result.lastIndex - 1], result.last()).second
            if (remainder.isZero) break
            result.add(scale(remainder, BigFraction.MINUS_ONE))
        }
        return@operation result
    }

    fun prepareSquareFree(value: RationalPolynomial): Iterator<RationalPolynomial?> =
        arithmetic.execution.iterator(sequence {
            if (value.degree <= 0) {
                yield(squareFree(value))
                return@sequence
            }
            val common = resumeArithmetic(prepareGcd(value, derivative(value)))
            val (quotient, remainder) = resumeArithmetic(prepareDivision(value, common))
            require(remainder.isZero) { "nonexact square-free polynomial division" }
            yield(monic(quotient))
        }.iterator())

    fun prepareGcd(left: RationalPolynomial, right: RationalPolynomial): Iterator<RationalPolynomial?> =
        arithmetic.execution.iterator(sequence {
            arithmetic.step()
            if (!left.sparse && !right.sparse) {
                if (left.isZero) {
                    yield(monic(right))
                    return@sequence
                }
                if (right.isZero) {
                    yield(monic(left))
                    return@sequence
                }
                var dividend = primitiveIntegers(left)
                var divisor = primitiveIntegers(right)
                while (divisor.isNotEmpty()) {
                    arithmetic.step()
                    val remainder = resumeArithmetic(preparePrimitivePseudoRemainder(dividend, divisor))
                    dividend = divisor
                    divisor = remainder
                    yield(null)
                }
                yield(monic(fromIntegers(dividend)))
                return@sequence
            }
            var dividend = left
            var divisor = right
            while (!divisor.isZero) {
                arithmetic.step()
                val remainder = remainder(dividend, divisor)
                dividend = divisor
                divisor = remainder
                yield(null)
            }
            yield(monic(dividend))
        }.iterator())

    fun prepareSquareFreeSturm(value: RationalPolynomial): Iterator<List<RationalPolynomial>?> =
        arithmetic.execution.iterator(sequence {
            require(value.degree > 0)
            if (!value.sparse) {
                val first = primitiveIntegers(value)
                val second = primitiveIntegerDerivative(first)
                val result = mutableListOf(fromIntegers(first), fromIntegers(second))
                var prev = first
                var curr = second
                while (curr.size > 1) {
                    arithmetic.step()
                    val remainder = resumeArithmetic(preparePrimitivePseudoRemainder(prev, curr))
                    if (remainder.isEmpty()) break
                    val negated = Array(remainder.size) { -remainder[it] }
                    result.add(fromIntegers(negated))
                    prev = curr
                    curr = negated
                    yield(null)
                }
                yield(result)
                return@sequence
            }
            val result = mutableListOf(value, derivative(value))
            while (true) {
                arithmetic.step()
                val remainder = remainder(result[result.lastIndex - 1], result.last())
                if (remainder.isZero) break
                result.add(scale(remainder, BigFraction.MINUS_ONE))
                yield(null)
            }
            yield(result)
        }.iterator())

    private fun primitiveIntegers(value: RationalPolynomial): Array<BigInt> {
        if (value.isZero) return emptyArray()
        val coefficients = value.coefficients
        var denominator = BIG_ONE
        for (coefficient in coefficients) {
            arithmetic.step(coefficient)
            if (arithmetic.execution.batching && denominator.magnitudeBitLength() > 4096) arithmetic.checkpoint()
            denominator = denominator / denominator.gcd(coefficient.den) * coefficient.den
        }
        val integers = Array(coefficients.size) { index ->
            val coefficient = coefficients[index]
            arithmetic.step(coefficient)
            coefficient.num * (denominator / coefficient.den)
        }
        return normalizePrimitive(integers, integers.lastIndex)
    }

    private fun primitiveIntegerDerivative(coefficients: Array<BigInt>): Array<BigInt> {
        if (coefficients.size <= 1) return emptyArray()
        val derived = Array(coefficients.size - 1) { index ->
            arithmetic.step()
            coefficients[index + 1] * bigIntOf((index + 1).toLong())
        }
        return normalizePrimitive(derived, derived.lastIndex)
    }

    private fun normalizePrimitive(values: Array<BigInt>, highest: Int): Array<BigInt> {
        var degree = highest
        while (degree >= 0 && values[degree].isZero()) degree--
        if (degree < 0) return emptyArray()
        var content = BIG_ZERO
        for (i in 0..degree) {
            val value = values[i]
            if (value.isZero()) continue
            arithmetic.step()
            if (arithmetic.execution.batching && content.magnitudeBitLength() > 4096) arithmetic.checkpoint()
            content = if (content.isZero()) value.abs() else content.gcd(value.abs())
            if (content == BIG_ONE) break
        }
        if (content <= BIG_ONE) {
            return if (degree == values.lastIndex) values else Array(degree + 1) { values[it] }
        }
        return Array(degree + 1) { index ->
            arithmetic.step()
            values[index] / content
        }
    }

    // Positive-multiplier pseudo-remainder keeps every remainder a primitive integer polynomial
    // with the exact same sign as the rational remainder at every real point.
    private fun primitivePseudoRemainder(dividend: Array<BigInt>, divisor: Array<BigInt>): Array<BigInt> {
        if (dividend.size < divisor.size) return dividend
        if (divisor.size == 1) return emptyArray()
        val degB = divisor.lastIndex
        val lcB = divisor[degB]
        val absLcB = lcB.abs()
        val negativeLead = lcB < BIG_ZERO
        val r = dividend.copyOf()
        var degR = r.lastIndex
        while (degR >= degB) {
            if (!r[degR].isZero()) {
                eliminateLeadingIntegerTerm(r, degR, divisor, absLcB, negativeLead)
            }
            degR--
            while (degR >= 0 && r[degR].isZero()) degR--
        }
        return normalizePrimitive(r, degR)
    }

    private fun preparePrimitivePseudoRemainder(
        dividend: Array<BigInt>,
        divisor: Array<BigInt>,
    ): Iterator<Array<BigInt>?> = arithmetic.execution.iterator(sequence {
        if (dividend.size < divisor.size) {
            yield(dividend)
            return@sequence
        }
        if (divisor.size == 1) {
            yield(emptyArray())
            return@sequence
        }
        val degB = divisor.lastIndex
        val lcB = divisor[degB]
        val absLcB = lcB.abs()
        val negativeLead = lcB < BIG_ZERO
        val r = dividend.copyOf()
        var degR = r.lastIndex
        var reductions = 0
        while (degR >= degB) {
            if (!r[degR].isZero()) {
                eliminateLeadingIntegerTerm(r, degR, divisor, absLcB, negativeLead)
                if (++reductions == ROOT_PREPARATION_BATCH) {
                    reductions = 0
                    yield(null)
                }
            }
            degR--
            while (degR >= 0 && r[degR].isZero()) degR--
        }
        yield(normalizePrimitive(r, degR))
    }.iterator())

    private fun eliminateLeadingIntegerTerm(
        r: Array<BigInt>,
        degR: Int,
        divisor: Array<BigInt>,
        absLcB: BigInt,
        negativeLead: Boolean,
    ) {
        val degB = divisor.lastIndex
        val lcR = r[degR]
        arithmetic.step()
        if (arithmetic.execution.batching && lcR.magnitudeBitLength() > 4096) arithmetic.checkpoint()
        val g = lcR.abs().gcd(absLcB)
        val u = absLcB / g
        val v = lcR / g
        val shift = degR - degB
        if (u != BIG_ONE) {
            for (i in 0 until shift) {
                arithmetic.step()
                if (!r[i].isZero()) r[i] = r[i] * u
            }
        }
        for (j in 0 until degB) {
            arithmetic.step()
            val leftTerm = if (u == BIG_ONE || r[shift + j].isZero()) r[shift + j] else r[shift + j] * u
            val bTerm = divisor[j]
            r[shift + j] = if (bTerm.isZero()) leftTerm else if (negativeLead) {
                leftTerm + v * bTerm
            } else {
                leftTerm - v * bTerm
            }
        }
        r[degR] = BIG_ZERO
    }

    private fun fromIntegers(coefficients: Array<BigInt>): RationalPolynomial =
        RationalPolynomial(coefficients.map {
            arithmetic.step()
            BigFraction.of(it, BIG_ONE)
        })

    fun variations(sequence: List<RationalPolynomial>, at: BigFraction): Int {
        var previous = 0
        var result = 0
        for (polynomial in sequence) {
            val sign = evaluate(polynomial, at).signum()
            if (sign == 0) continue
            if (previous != 0 && previous != sign) result++
            previous = sign
        }
        return result
    }

    fun variationsAtNegativeInfinity(sequence: List<RationalPolynomial>): Int {
        var previous = 0
        var result = 0
        for (polynomial in sequence) {
            arithmetic.step()
            val leadSign = polynomial[polynomial.degree].signum()
            val sign = if (polynomial.degree and 1 == 0) leadSign else -leadSign
            if (sign == 0) continue
            if (previous != 0 && previous != sign) result++
            previous = sign
        }
        return result
    }

    fun variationsAtPositiveInfinity(sequence: List<RationalPolynomial>): Int {
        var previous = 0
        var result = 0
        for (polynomial in sequence) {
            arithmetic.step()
            val sign = polynomial[polynomial.degree].signum()
            if (sign == 0) continue
            if (previous != 0 && previous != sign) result++
            previous = sign
        }
        return result
    }

    fun realRootCount(sequence: List<RationalPolynomial>): Int =
        variationsAtNegativeInfinity(sequence) - variationsAtPositiveInfinity(sequence)

    fun countOpen(sequence: List<RationalPolynomial>, interval: RationalInterval): Int =
        arithmetic.execution.operation {
            arithmetic.step()
            if (interval.isPoint) return@operation 0
            return@operation variations(sequence, interval.lower) - variations(sequence, interval.upper) -
                if (evaluate(sequence[0], interval.upper).isZero) 1 else 0
        }

    // Bisects a Cauchy-style root bound and counts roots per open interval with the Sturm sequence. A root of a
    // linear polynomial, or one hit by a bisection point, comes back as a point interval.
    fun isolate(value: RationalPolynomial): List<RationalInterval> = arithmetic.execution.operation {
        arithmetic.step()
        require(!value.isZero) { "zero polynomial has no finite root list" }
        if (value.degree == 0) return@operation emptyList()
        val polynomial = squareFree(value)
        if (polynomial.degree == 1) {
            val root = polynomial[0].negated() * polynomial[1].reciprocal()
            return@operation listOf(RationalInterval(root, root))
        }
        return@operation prepareIsolation(polynomial, sturm(polynomial)).complete()
    }

    fun prepareIsolation(
        polynomial: RationalPolynomial,
        sequence: List<RationalPolynomial>,
    ): Iterator<List<RationalInterval>?> = arithmetic.execution.iterator(sequence {
        var bound = BigFraction.ONE
        val leading = polynomial[polynomial.degree].reciprocal()
        polynomial.forEachCoefficient { degree, coefficient ->
            if (degree == polynomial.degree) return@forEachCoefficient
            val ratio = coefficient * leading
            val limit = (if (ratio.signum() < 0) ratio.negated() else ratio) + BigFraction.ONE
            while (bound <= limit) {
                arithmetic.step()
                bound = bound + bound
            }
        }
        val pending = mutableListOf(RationalInterval(bound.negated(), bound))
        val roots = mutableListOf<RationalInterval>()
        var intervals = 0
        while (pending.isNotEmpty()) {
            if (++intervals == ROOT_PREPARATION_BATCH) {
                intervals = 0
                yield(null)
            }
            arithmetic.step()
            val interval = pending.removeAt(pending.lastIndex)
            if (interval.isPoint) {
                roots.add(interval)
                continue
            }
            val count = countOpen(sequence, interval)
            if (count == 0) continue
            val lowerRoot = evaluate(polynomial, interval.lower).isZero
            val upperRoot = evaluate(polynomial, interval.upper).isZero
            if (count == 1 && !lowerRoot && !upperRoot) {
                roots.add(interval)
                continue
            }
            val midpoint = (interval.lower + interval.upper) * BigFraction.ofLong(2).reciprocal()
            pending.add(RationalInterval(midpoint, interval.upper))
            if (evaluate(polynomial, midpoint).isZero) pending.add(RationalInterval(midpoint, midpoint))
            pending.add(RationalInterval(interval.lower, midpoint))
        }
        yield(roots)
    }.iterator())

    private fun <T : Any> Iterator<T?>.complete(): T {
        while (true) next()?.let { return it }
    }

    private companion object {
        const val ROOT_PREPARATION_BATCH = 32
    }

    fun refine(polynomial: RationalPolynomial, interval: RationalInterval): RationalInterval =
        arithmetic.execution.operation {
            arithmetic.step()
            if (interval.isPoint) return@operation interval
            val midpoint = (interval.lower + interval.upper) * BigFraction.ofLong(2).reciprocal()
            val midSign = evaluate(polynomial, midpoint).signum()
            if (midSign == 0) return@operation RationalInterval(midpoint, midpoint)
            val lowSign = evaluate(polynomial, interval.lower).signum()
            val highSign = evaluate(polynomial, interval.upper).signum()
            if (lowSign != 0 && highSign != 0 && lowSign != highSign) {
                return@operation if (lowSign != midSign) RationalInterval(interval.lower, midpoint)
                else RationalInterval(midpoint, interval.upper)
            }
            val left = RationalInterval(interval.lower, midpoint)
            return@operation if (countOpen(sturm(polynomial), left) == 1) left
            else RationalInterval(midpoint, interval.upper)
        }
}
