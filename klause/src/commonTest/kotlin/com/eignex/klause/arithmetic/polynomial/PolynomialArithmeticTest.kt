package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.DENSE_COEFFICIENT_SLOTS
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialArithmeticTest {
    private val arithmetic = PolynomialArithmetic()
    private val x = Polynomial.variable(0)
    private val y = Polynomial.variable(1)

    @Test
    fun `sparse high degree substitution should charge only stored terms and powers`() {
        val work = ArithmeticBudget(ExecutionControl.Never, 1_000)
        val funded = PolynomialArithmetic(work)
        val high = funded.add(funded.power(x, 100_000_000), y)

        val substituted = funded.substitute(high, 0, Polynomial.ONE)

        assertEquals(arithmetic.add(y, Polynomial.ONE), substituted)
    }

    @Test
    fun `a sparse power should exhaust caller work before growing a large coefficient`() {
        val work = ArithmeticBudget(ExecutionControl.Never, 200)
        val funded = PolynomialArithmetic(work)

        assertFailsWith<PolynomialInterrupted> {
            funded.power(Polynomial.constant(BigFraction.ofLong(2)), 1_000_000)
        }
    }

    @Test
    fun `constant monomial multiplication should preserve sparse extreme exponents`() {
        val value = Monomial.of(mapOf(0 to Int.MAX_VALUE, Int.MAX_VALUE to 1))
        for (powers in listOf(emptyMap(), mapOf(9 to 0))) {
            val constant = Monomial.of(powers)

            assertEquals(value, constant.times(value))
            assertEquals(value, value.times(constant))
        }
    }

    @Test
    fun `monomial order should compare powers at the greatest coordinate first`() {
        for ((left, right, expected) in listOf(
            Triple(emptyMap<Int, Int>(), emptyMap(), 0),
            Triple(mapOf(3 to 1), emptyMap(), 1),
            Triple(mapOf(0 to Int.MAX_VALUE), mapOf(Int.MAX_VALUE to 1), -1),
            Triple(mapOf(7 to 2, 1 to 3), mapOf(7 to 2, 2 to 1), -1),
            Triple(mapOf(7 to 3), mapOf(7 to 2, 0 to Int.MAX_VALUE), 1),
            Triple(
                mapOf(Int.MAX_VALUE to Int.MAX_VALUE, 0 to 1),
                mapOf(Int.MAX_VALUE to Int.MAX_VALUE, 1 to 1),
                -1,
            ),
        )) {
            val a = Monomial.of(left)
            val b = Monomial.of(right)

            assertEquals(expected, a.compareTo(b))
            assertEquals(-expected, b.compareTo(a))
        }
    }

    @Test
    fun `canonical monomials should retain equality and hashes across insertion order and zero powers`() {
        for ((powers, equivalent) in listOf(
            mapOf(5 to 3, 0 to 2) to mapOf(0 to 2, 5 to 3),
            mapOf(0 to 2, 3 to 0, 5 to 3) to mapOf(5 to 3, 0 to 2),
            mapOf(9 to 0) to emptyMap(),
        )) {
            val a = Monomial.of(powers)
            val b = Monomial.of(equivalent)

            assertEquals(a, b)
            assertEquals(a.hashCode(), b.hashCode())
            assertEquals(0, a.compareTo(b))
        }
        assertEquals(Monomial.ONE.hashCode(), Monomial.of(emptyMap()).hashCode())
    }

    @Test
    fun `canonical term ordering should preserve coefficients at sparse extreme coordinates`() {
        val low = Monomial.of(mapOf(0 to Int.MAX_VALUE))
        val high = Monomial.of(mapOf(Int.MAX_VALUE to 1))
        val polynomial = Polynomial.of(
            listOf(
                PolynomialTerm(high, fraction(3)),
                PolynomialTerm(Monomial.ONE, fraction(1)),
                PolynomialTerm(low, fraction(2)),
            ),
        )

        val terms = polynomial.terms

        assertEquals(listOf(Monomial.ONE, low, high), terms.map { it.monomial })
        assertEquals(listOf(fraction(1), fraction(2), fraction(3)), terms.map { it.coefficient })
    }

    @Test
    fun `monomial multiplication should reject exponent overflow without changing its inputs`() {
        val left = Monomial.of(mapOf(0 to Int.MAX_VALUE))
        val right = Monomial.of(mapOf(0 to 1))

        assertFailsWith<IllegalArgumentException> { left.times(right) }

        assertEquals(Int.MAX_VALUE, left.exponent(0))
        assertEquals(1, right.exponent(0))
    }

    @Test
    fun `prepared multiplication should publish only the completed product`() {
        val value = arithmetic.power(arithmetic.add(x, y), 17)
        val pending = arithmetic.prepareMultiply(value, value)

        assertNull(pending.next())
        var result: Polynomial? = null
        while (result == null) result = pending.next()

        assertEquals(arithmetic.multiply(value, value), result)
    }

    @Test
    fun `prepared subresultants should retain exact shared factor coefficients`() {
        val left = arithmetic.multiply(
            arithmetic.multiply(arithmetic.subtract(x, constant(1)), arithmetic.subtract(x, constant(2))),
            arithmetic.subtract(x, constant(3)),
        )
        val right = arithmetic.multiply(
            arithmetic.subtract(x, constant(2)),
            arithmetic.subtract(arithmetic.scale(x, fraction(2)), constant(1)),
        )
        val pending = arithmetic.preparePrincipalSubresultants(left, right, 0)
        var result: List<Polynomial>? = null
        while (result == null) result = pending.next()

        assertEquals(listOf(Polynomial.ZERO, constant(5)), result)
    }

    @Test
    fun `the first subresultant should expose the single shared root`() {
        val shared = arithmetic.subtract(x, y)
        val left = arithmetic.multiply(shared, arithmetic.add(arithmetic.power(x, 2), Polynomial.ONE))
        val right = arithmetic.multiply(shared, arithmetic.subtract(x, constant(3)))

        val (constant, leading) = arithmetic.firstSubresultant(left, right, 0)

        assertEquals(constant(10), leading)
        assertEquals(arithmetic.multiply(leading, arithmetic.negate(y)), constant)
    }

    @Test
    fun `affine subresultants agree with Sylvester determinants without matrix allocation`() {
        val z = Polynomial.variable(2)
        for ((left, right) in listOf(
            arithmetic.add(arithmetic.multiply(y, x), Polynomial.ONE) to
                arithmetic.add(arithmetic.multiply(y, x), constant(2)),
            arithmetic.add(arithmetic.multiply(arithmetic.add(y, Polynomial.ONE), x),
                arithmetic.subtract(arithmetic.power(z, 2), Polynomial.ONE)) to
                arithmetic.add(arithmetic.multiply(arithmetic.subtract(y, Polynomial.ONE), x),
                    arithmetic.add(z, constant(2))),
        )) {
            val expected = arithmetic.resultant(left, right, 0)
            val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))

            val immediate = limited.principalSubresultants(left, right, 0)
            val pending = limited.preparePrincipalSubresultants(left, right, 0)
            var resumed: List<Polynomial>? = null
            while (resumed == null) resumed = pending.next()

            assertEquals(listOf(expected), immediate)
            assertEquals(immediate, resumed)
        }
    }

    @Test
    fun `affine subresultant products retain containing cancellation across checkpoints`() {
        val a = Polynomial.of((0..16).map { PolynomialTerm(Monomial.of(mapOf(1 to it)), BigFraction.ONE) })
        val b = Polynomial.of((0..16).map { PolynomialTerm(Monomial.of(mapOf(2 to it)), BigFraction.ONE) })
        val left = arithmetic.add(arithmetic.multiply(a, x), b)
        val right = arithmetic.add(arithmetic.multiply(b, x), a)
        var stopped = false
        val limited = PolynomialArithmetic(ExecutionControl { stopped }, PolynomialLimits(maxMatrixCells = 0))
        val pending = limited.preparePrincipalSubresultants(left, right, 0)

        assertNull(pending.next())
        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
    }

    @Test
    fun `solve cancellation should terminate prepared subresultants`() {
        var stopped = false
        val counted = PolynomialArithmetic(ExecutionControl { stopped })
        val pending = counted.preparePrincipalSubresultants(arithmetic.power(x, 3), arithmetic.add(x, y), 0)
        assertNull(pending.next())
        stopped = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
    }

    @Test
    fun `arithmetic observations preserve subresultants and native charges`() {
        val left = arithmetic.add(arithmetic.power(x, 2), y)
        val right = arithmetic.add(x, y)
        var plainCharges = 0L
        val plain = PolynomialArithmetic(ExecutionControl(accounting = WorkMeter { plainCharges += it }))
        var observedCharges = 0L
        val observed = PolynomialArithmetic(ExecutionControl(accounting = WorkMeter { observedCharges += it }))
        var lastLeft: Polynomial? = null
        var lastRight: Polynomial? = null
        var coordinate: Int? = null
        var index: Int? = null
        var divisor: Polynomial? = null
        observed.subresultantObserver = { a, b, variable, minor ->
            lastLeft = a
            lastRight = b
            coordinate = variable
            index = minor
        }
        observed.divisionObserver = { _, value -> divisor = value }

        val immediate = plain.principalSubresultants(left, right, 0)
        val pending = observed.preparePrincipalSubresultants(left, right, 0)
        var resumed: List<Polynomial>? = null
        while (resumed == null) resumed = pending.next()

        assertEquals(immediate, resumed)
        assertEquals(plainCharges, observedCharges)
        assertEquals(left, lastLeft)
        assertEquals(right, lastRight)
        assertEquals(0, coordinate)
        assertEquals(0, index)
        assertEquals(Polynomial.ONE, divisor)
    }

    @Test
    fun `subresultant observation retains a refused matrix request`() {
        val left = arithmetic.add(arithmetic.power(x, 2), y)
        val right = arithmetic.add(x, y)
        for (prepared in listOf(false, true)) {
            val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))
            var coordinate: Int? = null
            var index: Int? = null
            limited.subresultantObserver = { _, _, variable, minor ->
                coordinate = variable
                index = minor
            }

            val stopped = assertFailsWith<PolynomialResourceLimit> {
                if (prepared) {
                    val pending = limited.preparePrincipalSubresultants(left, right, 0)
                    do {
                        val step = pending.next()
                    } while (step == null)
                } else limited.principalSubresultants(left, right, 0)
            }

            assertEquals(PolynomialResource.MATRIX_CELLS, stopped.resource)
            assertEquals(0, coordinate)
            assertEquals(0, index)
        }
    }

    @Test
    fun `terms should merge and cancel independent of producer mutation`() {
        val powers = mutableMapOf(0 to 2)
        val monomial = Monomial.of(powers)
        val equivalent = Monomial.of(mapOf(0 to 2))
        val terms = mutableListOf(PolynomialTerm(monomial, BigFraction.ONE))
        val polynomial = Polynomial.of(terms)

        powers[0] = 7
        powers[5] = 1
        terms.clear()

        assertEquals(2, polynomial.degree(0))
        assertEquals(equivalent, monomial)
        assertEquals(equivalent.hashCode(), monomial.hashCode())
        assertEquals(0, equivalent.compareTo(monomial))
        assertEquals(listOf(0), monomial.variables)
        assertEquals(Polynomial.ZERO, arithmetic.subtract(polynomial, polynomial))
    }

    @Test
    fun `exact division should reconstruct a multivariate product`() {
        val divisor = arithmetic.add(x, y)
        val quotient = arithmetic.subtract(arithmetic.power(x, 2), y)
        val product = arithmetic.multiply(divisor, quotient)

        assertEquals(quotient, arithmetic.divideExact(product, divisor))
    }

    @Test
    fun `scalar exact division reconstructs multivariate coefficients`() {
        val polynomial = arithmetic.add(
            arithmetic.scale(arithmetic.multiply(arithmetic.power(x, 2), y), fraction(5) * fraction(7).reciprocal()),
            arithmetic.subtract(y, constant(3)),
        )
        for (dividend in listOf(Polynomial.ZERO, polynomial)) {
            for (coefficient in listOf(BigFraction.ONE, fraction(-1), fraction(2) * fraction(3).reciprocal())) {
                val divisor = Polynomial.constant(coefficient)

                val quotient = arithmetic.divideExact(dividend, divisor)

                assertEquals(dividend, arithmetic.multiply(quotient, divisor))
            }
        }
    }

    @Test
    fun `unit division completes within the containing work allowance`() {
        val dividend = Polynomial.of((0 until 128).map { exponent ->
            PolynomialTerm(Monomial.of(mapOf(0 to exponent, 1 to 1)), fraction(exponent.toLong() + 1))
        })
        var spent = 0L
        val counted = PolynomialArithmetic(ExecutionControl(Cancellation { spent >= 8 }, WorkMeter { spent += it }))

        val quotient = counted.divideExact(dividend, Polynomial.ONE)

        assertEquals(dividend, quotient)
    }

    @Test
    fun `scalar exact division observes containing cancellation`() {
        val stopped = PolynomialArithmetic(ExecutionControl { true })
        for (dividend in listOf(Polynomial.ZERO, y)) {
            for (divisor in listOf(Polynomial.ONE, constant(-1), constant(3))) {
                assertFailsWith<PolynomialInterrupted> { stopped.divideExact(dividend, divisor) }
            }
        }
    }

    @Test
    fun `exact division rejects a zero divisor`() {
        for (dividend in listOf(Polynomial.ZERO, y)) {
            assertFailsWith<IllegalArgumentException> { arithmetic.divideExact(dividend, Polynomial.ZERO) }
        }
    }

    @Test
    fun `prepared and eager subresultants retain the same native charges`() {
        val a = arithmetic.add(x, constant(2))
        val b = arithmetic.add(arithmetic.power(x, 2), constant(3))
        val c = arithmetic.add(x, constant(4))
        val d = arithmetic.add(arithmetic.power(x, 3), constant(5))
        val quadratic = arithmetic.add(arithmetic.scale(arithmetic.power(y, 2), fraction(2)),
            arithmetic.add(arithmetic.multiply(x, y), arithmetic.add(x, constant(1))))
        val linear = arithmetic.add(arithmetic.scale(y, fraction(3)), arithmetic.power(x, 2))
        val resultant = arithmetic.add(
            arithmetic.subtract(arithmetic.scale(arithmetic.power(x, 4), fraction(2)),
                arithmetic.scale(arithmetic.power(x, 3), fraction(3))),
            arithmetic.add(arithmetic.scale(x, fraction(9)), constant(9)),
        )
        for ((left, right, expected) in listOf(
            Triple(arithmetic.add(arithmetic.multiply(a, y), b),
                arithmetic.add(arithmetic.multiply(c, y), d),
                arithmetic.subtract(arithmetic.multiply(a, d), arithmetic.multiply(b, c))),
            Triple(quadratic, linear, resultant),
        )) {
            var eagerCharges = 0L
            val eager = PolynomialArithmetic(ExecutionControl(accounting = WorkMeter { eagerCharges += it }))
            var preparedCharges = 0L
            val prepared = PolynomialArithmetic(ExecutionControl(accounting = WorkMeter { preparedCharges += it }))

            val immediate = eager.principalSubresultants(left, right, 1)
            val pending = prepared.preparePrincipalSubresultants(left, right, 1)
            var resumed: List<Polynomial>? = null
            while (resumed == null) resumed = pending.next()

            assertEquals(listOf(expected), immediate)
            assertEquals(immediate, resumed)
            assertTrue(eagerCharges > 0)
            assertEquals(eagerCharges, preparedCharges)
        }
    }

    @Test
    fun `resultant should eliminate the selected variable with exact coefficients`() {
        val left = arithmetic.subtract(arithmetic.power(y, 2), x)
        val right = arithmetic.subtract(y, Polynomial.constant(BigFraction.ofLong(3)))

        val result = arithmetic.resultant(left, right, 1)

        assertEquals(arithmetic.subtract(Polynomial.constant(BigFraction.ofLong(9)), x), result)
    }

    @Test
    fun `principal subresultants should detect a shared factor beyond the resultant`() {
        val left = arithmetic.multiply(
            arithmetic.multiply(arithmetic.subtract(x, constant(1)), arithmetic.subtract(x, constant(2))),
            arithmetic.subtract(x, constant(3)),
        )
        val right = arithmetic.multiply(
            arithmetic.subtract(x, constant(2)),
            arithmetic.subtract(arithmetic.scale(x, fraction(2)), constant(1)),
        )

        val result = arithmetic.principalSubresultants(left, right, 0)

        assertEquals(listOf(Polynomial.ZERO, constant(5)), result)
    }

    @Test
    fun `constant and zero resultants should retain elimination semantics`() {
        for ((left, right, expected) in listOf(
            Triple(Polynomial.ZERO, x, Polynomial.ZERO),
            Triple(constant(3), arithmetic.power(x, 2), constant(9)),
            Triple(arithmetic.power(x, 2), constant(3), constant(9)),
            Triple(constant(2), constant(3), Polynomial.ONE),
        )) {
            assertEquals(expected, arithmetic.resultant(left, right, 0))
        }
    }

    @Test
    fun `substitution should detect a vanished leading coefficient`() {
        val polynomial = arithmetic.add(arithmetic.multiply(x, arithmetic.power(y, 2)), y)

        val specialized = arithmetic.substitute(polynomial, 0, Polynomial.ZERO)

        assertEquals(y, specialized)
    }

    @Test
    fun `cancelled projection should publish no partial determinant`() {
        var work = 0
        val cancelled =
            PolynomialArithmetic(ExecutionControl(Cancellation { work > 5 }, WorkMeter { work += it.toInt() }))

        assertFailsWith<PolynomialInterrupted> { cancelled.resultant(arithmetic.power(x, 3), arithmetic.add(x, y), 0) }
        assertTrue(work > 5)
    }

    @Test
    fun `default limits should admit dense coefficient buffers above 65536 while explicit caps still decline`() {
        assertEquals(65_537, arithmetic.denseSize(65_536))

        val bounded = PolynomialArithmetic(limits = PolynomialLimits(maxDenseCoefficients = 65_536))
        val failure = assertFailsWith<PolynomialResourceLimit> { bounded.denseSize(65_536) }

        assertEquals(PolynomialResource.DENSE_COEFFICIENTS, failure.resource)
    }

    @Test
    fun `dense expansion should decline before degree overflow or allocation`() {
        val huge = Polynomial.of(listOf(PolynomialTerm(Monomial.of(mapOf(0 to Int.MAX_VALUE)), BigFraction.ONE)))

        val failure = assertFailsWith<PolynomialResourceLimit> { arithmetic.coefficients(huge, 0) }

        assertEquals(PolynomialResource.DENSE_COEFFICIENTS, failure.resource)
    }

    @Test
    fun `projection matrix should respect the invocation allocation limit`() {
        val bounded = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 3))

        val failure = assertFailsWith<PolynomialResourceLimit> { bounded.resultant(x, arithmetic.add(x, y), 0) }

        assertEquals(PolynomialResource.MATRIX_CELLS, failure.resource)
    }

    @Test
    fun `an explicit unlimited allowance should also admit optional matrix work above the default`() {
        val unlimited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = null))

        unlimited.matrixCells(513, 513)
    }

    @Test
    fun `implicit Sylvester elimination should retain a resultant above the dense matrix limit`() {
        val polynomial = arithmetic.add(arithmetic.power(x, 512), Polynomial.ONE)
        val budget = ArithmeticBudget(ExecutionControl.Never, 200_000)
        val funded = PolynomialArithmetic(budget).also { budget.execution = it.execution }

        val resultant = funded.resultant(polynomial, x, 0)

        assertEquals(Polynomial.ONE, resultant)
    }

    @Test
    fun `implicit Sylvester projection should resume with the same exact result`() {
        val polynomial = arithmetic.add(arithmetic.power(x, 512), Polynomial.ONE)
        val budget = ArithmeticBudget(ExecutionControl.Never, 200_000)
        val funded = PolynomialArithmetic(budget).also { budget.execution = it.execution }
        val cursor = funded.preparePrincipalSubresultants(polynomial, x, 0)

        assertNull(cursor.next())
        val result = cursor.asSequence().filterNotNull().first()

        assertEquals(listOf(Polynomial.ONE), result)
    }

    @Test
    fun `large Sylvester elimination should stop on the caller work limit`() {
        val polynomial = arithmetic.add(arithmetic.power(x, 512), Polynomial.ONE)
        val allowance = 4_096L
        val budget = ArithmeticBudget(ExecutionControl.Never, allowance)
        val funded = PolynomialArithmetic(budget).also { budget.execution = it.execution }

        assertFailsWith<PolynomialInterrupted> { funded.resultant(polynomial, x, 0) }

        assertEquals(allowance, budget.spent)
    }

    @Test
    fun `cancelled implicit Sylvester projection should publish no coefficient`() {
        val polynomial = arithmetic.add(arithmetic.power(x, 512), Polynomial.ONE)
        var stopped = false
        val funded = PolynomialArithmetic(ExecutionControl { stopped })
        val cursor = funded.preparePrincipalSubresultants(polynomial, x, 0)
        assertNull(cursor.next())

        stopped = true

        assertFailsWith<PolynomialInterrupted> { cursor.next() }
    }

    @Test
    fun `sum of polynomials should match pairwise addition and cancel opposing terms`() {
        val wide = arithmetic.power(x, DENSE_COEFFICIENT_SLOTS)
        val operands = listOf(
            wide,
            y,
            arithmetic.scale(x, fraction(3)),
            arithmetic.negate(y),
            Polynomial.ZERO,
            arithmetic.scale(x, fraction(-3)),
        )

        val summed = arithmetic.sum(operands)
        val folded = operands.fold(Polynomial.ZERO, arithmetic::add)

        assertEquals(Polynomial.ZERO, arithmetic.sum(emptyList()))
        assertEquals(y, arithmetic.sum(listOf(y)))
        assertEquals(folded, summed)
        assertEquals(wide, summed)
        assertEquals(0, summed.wideUnivariateVariable)
    }

    @Test
    fun `monomial operations should preserve exponents across multiplication quotient and removal`() {
        val left = Monomial.of(mapOf(0 to 2, 5 to 3))
        val right = Monomial.of(mapOf(2 to 1, 5 to 2))

        val product = left.times(right)

        assertEquals(Monomial.of(mapOf(0 to 2, 2 to 1, 5 to 5)), product)
        assertEquals(right, product.quotient(left))
        assertEquals(left, product.quotient(right))
        assertEquals(Monomial.ONE, product.quotient(product))
        assertNull(left.quotient(right))
        assertEquals(Monomial.of(mapOf(0 to 2, 2 to 1)), product.without(5))
        assertEquals(Monomial.ONE, Monomial.variable(4).without(4))
        assertEquals(5, product.exponent(5))
        assertEquals(0, product.exponent(3))
    }

    private fun fraction(value: Long): BigFraction = BigFraction.ofLong(value)
    private fun constant(value: Long): Polynomial = Polynomial.constant(fraction(value))
}
