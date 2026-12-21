package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.resumeArithmetic
import com.eignex.util.numbers.BigFraction

internal class AlgebraicSpecialization(val base: AlgebraicReal, coefficients: List<RationalPolynomial>) {
    private val captured = coefficients.toList()
    val coefficients: List<RationalPolynomial> get() = captured.toList()
    val degree: Int get() = captured.lastIndex
}

internal typealias FieldPolynomial = List<RationalPolynomial>

internal class CorrelatedAlgebraicRoots(private val algebraic: AlgebraicArithmetic) {
    private val arithmetic = algebraic.arithmetic
    private val rational = RationalPolynomialArithmetic(arithmetic)

    fun prepareRoots(specialization: AlgebraicSpecialization): Iterator<List<AlgebraicReal>?> =
        arithmetic.execution.iterator(sequence {
            val coefficients = specialization.coefficients
            arithmetic.denseSize(coefficients.lastIndex)
            arithmetic.denseSize(specialization.base.definingPolynomial.degree)
            var modulus = resumeArithmetic(rational.prepareSquareFree(specialization.base.definingPolynomial))
            var common = modulus
            for (coefficient in coefficients) {
                arithmetic.step()
                arithmetic.denseSize(coefficient.degree)
                common = resumeArithmetic(rational.prepareGcd(common, coefficient))
            }
            // A null polynomial at an unselected conjugate makes the resultant identically zero.
            if (common.degree > 0) {
                val (quotient, remainder) = resumeArithmetic(rational.prepareDivision(modulus, common))
                check(remainder.isZero)
                modulus = quotient
            }
            // Remove unselected conjugates where the leading coefficient vanishes so degree cannot drop.
            if (coefficients.isNotEmpty()) {
                val leadCommon = resumeArithmetic(rational.prepareGcd(modulus, coefficients.last()))
                if (leadCommon.degree > 0 && leadCommon.degree < modulus.degree &&
                    algebraic.signAt(coefficients.last(), specialization.base) != 0
                ) {
                    val (quotient, remainder) = resumeArithmetic(rational.prepareDivision(modulus, leadCommon))
                    check(remainder.isZero)
                    modulus = quotient
                }
            }
            val reduced = coefficients.map {
                arithmetic.step()
                resumeArithmetic(rational.prepareDivision(it, modulus)).second
            }
            if (reduced.all {
                    arithmetic.step()
                    it.degree <= 0
                }) {
                val constants = RationalPolynomial(reduced.map {
                    arithmetic.step()
                    it[0]
                })
                yield(resumeArithmetic(algebraic.prepareRoots(constants)))
                return@sequence
            }
            if (reduced.size == 2) {
                try {
                    val field = AlgebraicRootField(algebraic, specialization.base, modulus)
                    val expression = resumeArithmetic(field.prepareLinearRoot(reduced[0], reduced[1]))
                    yield(listOf(resumeArithmetic(algebraic.prepareEvaluation(expression, specialization.base))))
                    return@sequence
                } catch (_: PolynomialResourceLimit) {
                    // The image's matrix can be larger than the joint linear resultant's matrix.
                }
            }
            val relation = Polynomial.of(buildList {
                for ((degree, coefficient) in reduced.withIndex()) {
                    coefficient.forEachCoefficient { exponent, value ->
                        arithmetic.step()
                        if (!value.isZero) add(PolynomialTerm(Monomial.of(mapOf(0 to exponent, 1 to degree)), value))
                    }
                }
            })
            val defining = Polynomial.of(modulus.coefficients.mapIndexed { exponent, coefficient ->
                arithmetic.step()
                PolynomialTerm(Monomial.of(mapOf(0 to exponent)), coefficient)
            })
            val resultant = resumeArithmetic(arithmetic.prepareResultant(defining, relation, 0))
            check(resultant.variables.all { it == 1 })
            val annihilator = RationalPolynomial(arithmetic.coefficients(resultant, 1).mapStored(
                BigFraction.ZERO, { it.isZero },
            ) {
                arithmetic.step()
                it.coefficient(Monomial.ONE)
            })
            val field = AlgebraicRootField(algebraic, specialization.base, modulus)
            val sequence = resumeArithmetic(field.prepareSturm(reduced))
            val candidates = resumeArithmetic(algebraic.prepareRoots(annihilator))
            val checked = ArrayList<AlgebraicReal>()
            for ((index, candidate) in candidates.withIndex()) {
                arithmetic.step()
                val matches = candidate.rational?.let { field.sign(field.evaluate(reduced, it)) == 0 }
                    ?: (field.countOpen(sequence, candidate.interval) == 1)
                if (matches) {
                    val lifted = if (candidate.rational == null) {
                        AlgebraicReal(
                            candidate.definingPolynomial,
                            candidate.rootIndex,
                            candidate.interval,
                            lift = AlgebraicLift(specialization.base, reduced),
                        )
                    } else candidate
                    checked.add(lifted)
                }
                if ((index + 1) % 32 == 0) yield(null)
            }
            yield(checked)
        }.iterator())
}

internal class AlgebraicRootField(
    private val algebraic: AlgebraicArithmetic,
    private val base: AlgebraicReal,
    private var modulus: RationalPolynomial,
) {
    private val arithmetic = algebraic.arithmetic
    private val rational = RationalPolynomialArithmetic(arithmetic)

    val currentModulus: RationalPolynomial get() = modulus

    fun reduce(value: RationalPolynomial): RationalPolynomial = rational.divide(value, modulus).second

    fun sign(value: RationalPolynomial): Int {
        arithmetic.step()
        val reduced = reduce(value)
        if (reduced.degree <= 0) return reduced[0].signum()
        val result = algebraic.signAt(reduced, base)
        if (result == 0) {
            // Defining polynomials need not be irreducible; keep the factors containing this root.
            modulus = rational.gcd(modulus, reduced)
        }
        return result
    }

    private fun add(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial =
        reduce(rational.add(left, right))

    private fun negate(value: RationalPolynomial): RationalPolynomial =
        rational.scale(value, BigFraction.MINUS_ONE)

    private fun multiply(left: RationalPolynomial, right: RationalPolynomial): RationalPolynomial =
        reduce(rational.multiply(reduce(left), reduce(right)))

    private fun prepareInverse(value: RationalPolynomial): Iterator<RationalPolynomial?> =
        arithmetic.execution.iterator(sequence {
            require(sign(value) != 0)
            while (true) {
                arithmetic.step()
                var a = modulus
                var b = reduce(value)
                var first = RationalPolynomial.ZERO
                var second = RationalPolynomial.ONE
                while (!b.isZero) {
                    arithmetic.step()
                    val (quotient, remainder) = resumeArithmetic(rational.prepareDivision(a, b))
                    val next = rational.add(first, negate(rational.multiply(quotient, second)))
                    a = b
                    b = remainder
                    first = second
                    second = next
                    yield(null)
                }
                if (a.degree == 0) {
                    yield(reduce(rational.scale(first, a[0].reciprocal())))
                    return@sequence
                }
                // value is nonzero at base, so the common factor cannot contain the selected root.
                modulus = rational.divideExact(modulus, a)
                yield(null)
            }
        }.iterator())

    fun prepareLinearRoot(
        constant: RationalPolynomial,
        leading: RationalPolynomial,
    ): Iterator<RationalPolynomial?> =
        arithmetic.execution.iterator(sequence {
            yield(negate(multiply(constant, resumeArithmetic(prepareInverse(leading)))))
        }.iterator())

    fun linearRoot(constant: RationalPolynomial, leading: RationalPolynomial): RationalPolynomial {
        val iterator = prepareLinearRoot(constant, leading)
        while (true) iterator.next()?.let { return it }
    }

    fun normalize(value: FieldPolynomial): FieldPolynomial {
        arithmetic.step()
        arithmetic.denseSize(value.lastIndex)
        var size = value.size
        while (size > 0 && sign(value[size - 1]) == 0) size--
        return value.take(size)
    }

    private fun derivative(value: FieldPolynomial): FieldPolynomial = normalize(
        (1 until value.size).map {
            arithmetic.step()
            rational.scale(value[it], BigFraction.ofLong(it.toLong()))
        },
    )

    private suspend fun <T : Any> SequenceScope<T?>.remainder(
        left: FieldPolynomial,
        right: FieldPolynomial,
    ): FieldPolynomial {
        val divisor = normalize(right)
        require(divisor.isNotEmpty())
        val leadingInverse = resumeArithmetic(prepareInverse(divisor.last()))
        var remaining = normalize(left)
        while (remaining.size >= divisor.size) {
            arithmetic.step()
            val shift = remaining.size - divisor.size
            val coefficient = multiply(remaining.last(), leadingInverse)
            val next = remaining.toMutableList()
            for (index in divisor.indices) {
                arithmetic.step()
                next[index + shift] = add(next[index + shift], negate(multiply(coefficient, divisor[index])))
            }
            remaining = normalize(next)
            yield(null)
        }
        return remaining
    }

    fun gcd(left: FieldPolynomial, right: FieldPolynomial): FieldPolynomial {
        val iterator = arithmetic.execution.iterator(sequence {
            var a = normalize(left)
            var b = normalize(right)
            while (b.isNotEmpty()) {
                arithmetic.step()
                val rem = remainder(a, b)
                a = b
                b = rem
                yield(null)
            }
            yield(a)
        }.iterator())
        while (true) iterator.next()?.let { return it }
    }

    fun prepareSturm(value: FieldPolynomial): Iterator<List<FieldPolynomial>?> =
        arithmetic.execution.iterator(sequence {
            val polynomial = normalize(value)
            require(polynomial.size > 1)
            val sequence = mutableListOf(polynomial, derivative(polynomial))
            while (true) {
                arithmetic.step()
                val next = remainder(sequence[sequence.lastIndex - 1], sequence.last())
                if (next.isEmpty()) {
                    yield(sequence)
                    return@sequence
                }
                sequence.add(next.map {
                    arithmetic.step()
                    negate(it)
                })
                yield(null)
            }
        }.iterator())

    fun evaluate(value: FieldPolynomial, at: BigFraction): RationalPolynomial {
        var result = RationalPolynomial.ZERO
        for (coefficient in value.asReversed()) {
            arithmetic.step()
            result = add(rational.scale(result, at), coefficient)
        }
        return result
    }

    private fun sideSign(value: FieldPolynomial, at: BigFraction, fromRight: Boolean): Int {
        var polynomial = value
        var order = 0
        while (polynomial.isNotEmpty()) {
            arithmetic.step()
            val sign = sign(evaluate(polynomial, at))
            if (sign != 0) return if (fromRight || order % 2 == 0) sign else -sign
            polynomial = derivative(polynomial)
            order++
        }
        error("zero polynomial in Sturm sequence")
    }

    private fun variations(sequence: List<FieldPolynomial>, at: BigFraction, fromRight: Boolean): Int {
        var previous = 0
        var count = 0
        for (polynomial in sequence) {
            arithmetic.step()
            val sign = sideSign(polynomial, at, fromRight)
            if (previous != 0 && sign != previous) count++
            previous = sign
        }
        return count
    }

    fun countOpen(sequence: List<FieldPolynomial>, interval: RationalInterval): Int {
        arithmetic.step()
        val count = variations(sequence, interval.lower, true) - variations(sequence, interval.upper, false)
        check(count in 0..1) { "specialized roots escaped their annihilator" }
        return count
    }
}
