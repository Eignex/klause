package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.util.work.complete
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PolynomialProjectionTest {
    private val arithmetic = PolynomialArithmetic()
    private val x = Polynomial.variable(0)
    private val y = Polynomial.variable(1)

    @Test
    fun `common monomial boundaries avoid higher degree matrices while retaining zero fibers`() {
        val factor = arithmetic.multiply(arithmetic.power(x, 2), arithmetic.power(y, 2))
        val inputs = listOf(arithmetic.multiply(factor, arithmetic.add(x, y)),
            arithmetic.multiply(factor, arithmetic.subtract(x, y)))
        val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))

        val projection = project(inputs, 2, limited)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
        assertTrue(projection.polynomials(1).all { it.degree(1) <= 1 })
        assertTrue(projection.polynomials(1).any { arithmetic.substitute(it, 1, Polynomial.ZERO).isZero })
    }

    @Test
    fun `constant leading coefficients exclude reductum only root boundaries`() {
        val polynomial = arithmetic.multiply(arithmetic.add(y, x),
            arithmetic.add(arithmetic.power(y, 2), Polynomial.ONE))

        val projection = project(listOf(polynomial), 2)

        assertFalse(hasBoundary(projection, BigFraction.ofLong(2).reciprocal()))
    }

    @Test
    fun `projection should separate coincident sections of different polynomials`() {
        val polynomials = listOf(arithmetic.subtract(y, x), arithmetic.add(y, x))

        val projection = project(polynomials, 2)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `projection should separate distinct root changes of a repeated polynomial`() {
        val quadratic = arithmetic.add(arithmetic.add(arithmetic.power(y, 2), y), x)
        val polynomial = arithmetic.power(quadratic, 2)

        val projection = project(listOf(polynomial), 2)

        assertTrue(hasBoundary(projection, BigFraction.ofLong(4).reciprocal()))
    }

    @Test
    fun `projection should retain the boundary where a leading coefficient vanishes`() {
        val polynomial = arithmetic.subtract(
            arithmetic.add(arithmetic.multiply(x, arithmetic.power(y, 2)), y),
            Polynomial.ONE,
        )

        val projection = project(listOf(polynomial), 2)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `projection should preserve lower variable boundaries through an absent dimension`() {
        val polynomials = listOf(arithmetic.subtract(x, Polynomial.ONE), y)

        val projection = project(polynomials, 3)

        assertTrue(hasBoundary(projection, BigFraction.ONE))
    }

    @Test
    fun `projection should separate equal degree polynomials sharing specialized roots`() {
        val base = arithmetic.subtract(arithmetic.power(y, 2), Polynomial.ONE)
        val mixed = arithmetic.multiply(x, y)
        val polynomials = listOf(arithmetic.add(base, mixed), arithmetic.subtract(base, mixed))

        val projection = project(polynomials, 2)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `zero and rational constants should introduce no section boundaries`() {
        val projection = project(listOf(Polynomial.ZERO, Polynomial.ONE), 2)

        assertEquals(0L, projection.polynomialCount)
    }

    @Test
    fun `producer and returned list mutations should not change projection boundaries`() {
        val producer = mutableListOf(arithmetic.subtract(arithmetic.power(y, 2), x))
        val projection = project(producer, 2)

        producer.clear()
        runCatching { (projection.polynomials(0) as MutableList<Polynomial>).clear() }

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `resource limited projection should publish no partial family`() {
        val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))
        val polynomial = arithmetic.subtract(arithmetic.power(y, 2), x)

        assertFailsWith<PolynomialResourceLimit> {
            project(listOf(polynomial), 2, limited)
        }
    }

    @Test
    fun `bounded subresultant cache retains existing entries once capacity is reached`() {
        val first = arithmetic.subtract(arithmetic.power(y, 2), x)
        val second = arithmetic.subtract(arithmetic.power(y, 3), x)
        val cache = ProjectionSubresultantCache(maxEntries = 1)

        cache.putDiscriminant(first, 1, listOf(x))
        cache.putDiscriminant(second, 1, listOf(x))

        assertEquals(1, cache.size)
        assertEquals(listOf(x), cache.getDiscriminant(first, 1))
        assertNull(cache.getDiscriminant(second, 1))
    }

    private fun project(
        polynomials: List<Polynomial>,
        variableCount: Int,
        using: PolynomialArithmetic = arithmetic,
    ): PolynomialProjection = PolynomialProjection.prepare(polynomials, variableCount, using).complete()

    private fun hasBoundary(projection: PolynomialProjection, at: BigFraction): Boolean =
        projection.polynomials(0).any { polynomial ->
            val specialized = arithmetic.substitute(polynomial, 0, Polynomial.constant(at))
            specialized.coefficient(Monomial.ONE).isZero
        }
}
