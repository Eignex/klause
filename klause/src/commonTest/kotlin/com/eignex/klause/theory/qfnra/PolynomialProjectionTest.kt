package com.eignex.klause.theory.qfnra

import com.eignex.klause.arithmetic.polynomial.Monomial
import com.eignex.klause.arithmetic.polynomial.Polynomial
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialLimits
import com.eignex.klause.arithmetic.polynomial.PolynomialResourceLimit
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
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

        val projection = PolynomialProjection.compute(inputs, 2, limited)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
        assertTrue(projection.polynomials(1).all { it.degree(1) <= 1 })
        assertTrue(projection.polynomials(1).any { arithmetic.substitute(it, 1, Polynomial.ZERO).isZero })
    }

    @Test
    fun `required zero products retain their whole root equation`() {
        val equation = arithmetic.multiply(x, y)

        val projection = PolynomialProjection.compute(listOf(equation), 2, arithmetic,
            listOf(equation), nonzeroVariables = setOf(0))

        assertEquals(equation, projection.rootSection(1)?.polynomial)
        assertFalse(projection.inconsistentEquations)
    }

    @Test
    fun `required nonzero products retain their graph rewrite contradiction`() {
        val equation = arithmetic.add(y, Polynomial.ONE)
        val nonzero = arithmetic.multiply(x, equation)

        val projection = PolynomialProjection.compute(listOf(equation, nonzero), 2, arithmetic,
            listOf(equation), nonzeroPolynomials = listOf(nonzero))

        assertTrue(projection.inconsistentEquations)
    }

    @Test
    fun `elimination observations preserve boundaries and native charges`() {
        val equation = arithmetic.subtract(arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2)),
            Polynomial.ONE)
        val inputs = listOf(equation, arithmetic.subtract(y, x))
        var plainCharges = 0L
        val plainMeter = WorkMeter { plainCharges += it }
        val plain = PolynomialArithmetic(ExecutionControl(accounting = plainMeter))
        var observedCharges = 0L
        val observedMeter = WorkMeter { observedCharges += it }
        val observed = PolynomialArithmetic(ExecutionControl(accounting = observedMeter))
        val events = ArrayList<Pair<Int, List<Polynomial>>>()
        val equations = ArrayList<Polynomial?>()
        val pending = PolynomialProjection.prepare(inputs, 2, observed, listOf(equation),
            onElimination = { variable, family, required ->
                events.add(variable to family.toList())
                equations.add(required)
            })

        val expected = PolynomialProjection.compute(inputs, 2, plain, listOf(equation))
        var actual: PolynomialProjection? = null
        while (actual == null) actual = pending.next()

        assertEquals(plainCharges, observedCharges)
        assertEquals(listOf(1 to inputs), events)
        assertEquals(listOf<Polynomial?>(equation), equations)
        for (level in 0..1) {
            assertEquals(expected.variable(level), actual.variable(level))
            assertEquals(expected.polynomials(level), actual.polynomials(level))
        }
    }

    @Test
    fun `nonzero constant resultants refute incompatible required equations`() {
        val first = arithmetic.subtract(arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2)),
            Polynomial.ONE)
        val second = arithmetic.add(first, Polynomial.ONE)

        val projection = PolynomialProjection.compute(listOf(first, second), 2,
            arithmetic, listOf(first, second))

        assertTrue(projection.inconsistentEquations)
    }

    @Test
    fun `a required equation avoids unrelated boundary pair matrices`() {
        val equation = arithmetic.subtract(arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2)),
            Polynomial.ONE)
        val first = arithmetic.add(arithmetic.power(y, 3), arithmetic.power(x, 3))
        val second = arithmetic.subtract(arithmetic.power(y, 3), arithmetic.power(x, 3))
        val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25))

        val projection = PolynomialProjection.compute(listOf(equation, first, second), 2, limited,
            listOf(equation), intArrayOf(0, 1))

        assertEquals(equation, projection.rootSection(1)?.polynomial)
        assertTrue(projection.polynomials(0).isNotEmpty())
    }

    @Test
    fun `constant leading coefficients exclude reductum only root boundaries`() {
        val polynomial = arithmetic.multiply(arithmetic.add(y, x),
            arithmetic.add(arithmetic.power(y, 2), Polynomial.ONE))

        val projection = PolynomialProjection.compute(listOf(polynomial), 2, arithmetic)

        assertFalse(hasBoundary(projection, BigFraction.ofLong(2).reciprocal()))
    }

    @Test
    fun `a supplied coordinate order retains its projected root change boundary`() {
        val polynomial = arithmetic.subtract(arithmetic.power(x, 2), y)

        val projection = PolynomialProjection.compute(listOf(polynomial), 2, arithmetic,
            preferredOrder = intArrayOf(1, 0))

        assertEquals(1, projection.variable(0))
        assertEquals(0, projection.variable(1))
        assertTrue(projection.polynomials(0).any {
            arithmetic.substitute(it, 1, Polynomial.ZERO).isZero
        })
    }

    @Test
    fun `projection should separate a change in the number of real sections`() {
        val polynomial = arithmetic.subtract(arithmetic.power(y, 2), x)

        val projection = PolynomialProjection.compute(listOf(polynomial), 2, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `projection should separate coincident sections of different polynomials`() {
        val polynomials = listOf(arithmetic.subtract(y, x), arithmetic.add(y, x))

        val projection = PolynomialProjection.compute(polynomials, 2, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `projection should separate distinct root changes of a repeated polynomial`() {
        val quadratic = arithmetic.add(arithmetic.add(arithmetic.power(y, 2), y), x)
        val polynomial = arithmetic.power(quadratic, 2)

        val projection = PolynomialProjection.compute(listOf(polynomial), 2, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ofLong(4).reciprocal()))
    }

    @Test
    fun `projection should retain the boundary where a leading coefficient vanishes`() {
        val polynomial = arithmetic.subtract(
            arithmetic.add(arithmetic.multiply(x, arithmetic.power(y, 2)), y),
            Polynomial.ONE,
        )

        val projection = PolynomialProjection.compute(listOf(polynomial), 2, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `projection should preserve lower variable boundaries through an absent dimension`() {
        val polynomials = listOf(arithmetic.subtract(x, Polynomial.ONE), y)

        val projection = PolynomialProjection.compute(polynomials, 3, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ONE))
    }

    @Test
    fun `projection should separate equal degree polynomials sharing specialized roots`() {
        val base = arithmetic.subtract(arithmetic.power(y, 2), Polynomial.ONE)
        val mixed = arithmetic.multiply(x, y)
        val polynomials = listOf(arithmetic.add(base, mixed), arithmetic.subtract(base, mixed))

        val projection = PolynomialProjection.compute(polynomials, 2, arithmetic)

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `zero and rational constants should introduce no section boundaries`() {
        val projection = PolynomialProjection.compute(listOf(Polynomial.ZERO, Polynomial.ONE), 2, arithmetic)

        assertEquals(0L, projection.polynomialCount)
    }

    @Test
    fun `producer and returned list mutations should not change projection boundaries`() {
        val producer = mutableListOf(arithmetic.subtract(arithmetic.power(y, 2), x))
        val projection = PolynomialProjection.compute(producer, 2, arithmetic)

        producer.clear()
        runCatching { (projection.polynomials(0) as MutableList<Polynomial>).clear() }

        assertTrue(hasBoundary(projection, BigFraction.ZERO))
    }

    @Test
    fun `resource limited projection should publish no partial family`() {
        val limited = PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0))
        val polynomial = arithmetic.subtract(arithmetic.power(y, 2), x)

        assertFailsWith<PolynomialResourceLimit> {
            PolynomialProjection.compute(listOf(polynomial), 2, limited)
        }
    }

    @Test
    fun `cached principal subresultants reuse prior pairs across growing families`() {
        val polynomials = (1..6).map { k ->
            val offset = Polynomial.constant(BigFraction.ofLong(k.toLong()))
            val linear = arithmetic.scale(arithmetic.multiply(x, y), BigFraction.ofLong(k.toLong()))
            arithmetic.subtract(
                arithmetic.add(arithmetic.power(y, 3), linear),
                arithmetic.add(arithmetic.power(x, 2), offset),
            )
        }
        var uncachedWork = 0L
        val uncachedMeter = WorkMeter { uncachedWork += it }
        val uncachedArithmetic = PolynomialArithmetic(ExecutionControl(accounting = uncachedMeter))
        val uncachedProjections = (1..polynomials.size).map { size ->
            PolynomialProjection.compute(polynomials.take(size), 2, uncachedArithmetic)
        }

        var cachedWork = 0L
        val cachedMeter = WorkMeter { cachedWork += it }
        val cachedArithmetic = PolynomialArithmetic(ExecutionControl(accounting = cachedMeter))
        val cache = ProjectionSubresultantCache()
        val cachedProjections = (1..polynomials.size).map { size ->
            val pending = PolynomialProjection.prepare(
                polynomials.take(size), 2, cachedArithmetic, subresultantCache = cache,
            )
            var projection: PolynomialProjection? = null
            while (projection == null) projection = pending.next()
            projection
        }

        for (i in polynomials.indices) {
            for (level in 0..1) {
                assertEquals(uncachedProjections[i].variable(level), cachedProjections[i].variable(level))
                assertEquals(uncachedProjections[i].polynomials(level), cachedProjections[i].polynomials(level))
            }
        }
        assertTrue(cachedWork * 2 < uncachedWork, "cached=$cachedWork uncached=$uncachedWork")
    }

    @Test
    fun `cached principal subresultants keep required equation decisions local to each family`() {
        val first = arithmetic.subtract(arithmetic.add(arithmetic.power(x, 2), arithmetic.power(y, 2)),
            Polynomial.ONE)
        val second = arithmetic.add(first, Polynomial.ONE)
        val cache = ProjectionSubresultantCache()

        fun run(required: List<Polynomial>): PolynomialProjection {
            val pending = PolynomialProjection.prepare(
                listOf(first, second), 2, arithmetic, required, subresultantCache = cache,
            )
            var projection: PolynomialProjection? = null
            while (projection == null) projection = pending.next()
            return projection
        }

        val unconstrained = run(emptyList())
        val requiredBoth = run(listOf(first, second))
        val unconstrainedAgain = run(emptyList())

        assertFalse(unconstrained.inconsistentEquations)
        assertTrue(requiredBoth.inconsistentEquations)
        assertFalse(unconstrainedAgain.inconsistentEquations)
        assertEquals(unconstrained.polynomials(0), unconstrainedAgain.polynomials(0))
        assertEquals(unconstrained.polynomials(1), unconstrainedAgain.polynomials(1))
    }

    @Test
    fun `bounded subresultant cache retains existing entries once capacity is reached`() {
        val first = arithmetic.subtract(arithmetic.power(y, 2), x)
        val second = arithmetic.subtract(arithmetic.power(y, 3), x)
        val cache = ProjectionSubresultantCache(maxEntries = 1)

        val p1 = PolynomialProjection.prepare(listOf(first), 2, arithmetic, subresultantCache = cache)
        while (p1.next() == null) {
            // Drain projection steps.
        }
        val sizeAfterFirst = cache.size
        val p2 = PolynomialProjection.prepare(listOf(second), 2, arithmetic, subresultantCache = cache)
        while (p2.next() == null) {
            // Drain projection steps.
        }

        assertEquals(1, sizeAfterFirst)
        assertEquals(1, cache.size)
        assertTrue(cache.getDiscriminant(first, 1) != null || cache.getDiscriminant(second, 1) == null)
    }

    private fun hasBoundary(projection: PolynomialProjection, at: BigFraction): Boolean =
        projection.polynomials(0).any { polynomial ->
            val specialized = arithmetic.substitute(polynomial, 0, Polynomial.constant(at))
            specialized.coefficient(Monomial.ONE).isZero
        }
}
