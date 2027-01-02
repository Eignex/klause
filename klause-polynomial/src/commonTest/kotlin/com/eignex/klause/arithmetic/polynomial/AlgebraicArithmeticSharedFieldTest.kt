package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.RationalPolynomial
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class AlgebraicArithmeticSharedFieldTest {
    private val polynomial = PolynomialArithmetic()
    private val arithmetic = AlgebraicArithmetic(polynomial)

    @Test
    fun `linear shared lifting should retain the root relation for later arithmetic`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val x = Polynomial.variable(0)
        val relation = polynomial.subtract(Polynomial.variable(1),
            polynomial.subtract(polynomial.power(x, 2), Polynomial.ONE))
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to base))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))

        val root = caller.roots(specialized).single()
        val sum = caller.add(root, base)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-11, -3, 3, 1), sum))
    }

    @Test
    fun `linear shared lifting should retain an admitted joint resultant after image refusal`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val relation = polynomial.subtract(polynomial.multiply(Polynomial.variable(0), Polynomial.variable(1)),
            Polynomial.ONE)
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to base))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 16)))

        val root = caller.roots(specialized).single()

        assertEquals(0, arithmetic.compare(arithmetic.multiply(base, root), arithmetic.rational(BigFraction.ONE)))
    }

    @Test
    fun `related coordinates should share a single coefficient elimination field`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val square = arithmetic.power(base, 2)
        val z = Polynomial.variable(2)
        val relation = polynomial.add(polynomial.add(polynomial.power(z, 2),
            polynomial.multiply(Polynomial.variable(0), z)), Polynomial.variable(1))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))

        val roots = caller.roots(caller.specialize(relation, 2, mapOf(0 to base, 1 to square)))

        assertTrue(roots.isEmpty())
    }

    @Test
    fun `shared coordinate capture should distinguish different indexed conjugates`() {
        val bases = arithmetic.roots(RationalPolynomial.of(-2, 0, 1))
        val relation = polynomial.subtract(Polynomial.variable(2),
            polynomial.add(Polynomial.variable(0), Polynomial.variable(1)))

        val roots = arithmetic.roots(arithmetic.specialize(relation, 2,
            mapOf(0 to bases.first(), 1 to bases.last())))

        assertEquals(1, roots.size)
        assertEquals(0, arithmetic.sign(roots.single()))
    }

    @Test
    fun `captured related coordinates should use the lifting caller after producer cancellation`() {
        var cancelled = false
        val producer = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled }))
        val base = producer.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val square = producer.power(base, 2)
        val z = Polynomial.variable(2)
        val relation = polynomial.add(polynomial.add(polynomial.power(z, 2),
            polynomial.multiply(Polynomial.variable(0), z)), Polynomial.variable(1))
        val specialized = producer.specialize(relation, 2, mapOf(0 to base, 1 to square))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))
        cancelled = true

        val roots = caller.roots(specialized)

        assertTrue(roots.isEmpty())
    }

    @Test
    fun `shared affine images should multiply within a single image elimination matrix`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val left = arithmetic.evaluate(RationalPolynomial.of(1, 1), base)
        val right = arithmetic.evaluate(RationalPolynomial.of(-1, 0, 1), base)
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))

        val product = limited.multiply(left, right)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-9, 9, -3, 1), product))
    }

    @Test
    fun `refined nested images should retain their common primitive root`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val square = arithmetic.evaluate(RationalPolynomial.of(0, 0, 1), base)
        val fourth = arithmetic.power(arithmetic.refine(square), 2)
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))

        val sum = limited.add(fourth, square)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-20, -12, 0, 1), sum))
    }

    @Test
    fun `images of distinct conjugates should preserve their separate root choices`() {
        val bases = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 0, 1))
        val left = arithmetic.evaluate(RationalPolynomial.of(1, 1), bases.last())
        val right = arithmetic.evaluate(RationalPolynomial.of(-1, 1), bases.first())

        val sum = arithmetic.add(left, right)

        assertEquals(0, arithmetic.sign(sum))
    }

    @Test
    fun `shared images should use the requesting caller after producer cancellation`() {
        var cancelled = false
        val producer = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled }))
        val base = producer.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val square = producer.evaluate(RationalPolynomial.of(0, 0, 1), base)
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))
        cancelled = true

        val sum = caller.add(base, square)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-6, -6, 0, 1), sum))
    }

    @Test
    fun `interrupted image arithmetic should leave owned values usable by another caller`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val square = arithmetic.evaluate(RationalPolynomial.of(0, 0, 1), base)
        val interrupted = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { true }))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 25)))

        assertFailsWith<PolynomialInterrupted> { interrupted.add(base, square) }
        val sum = caller.add(base, square)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-6, -6, 0, 1), sum))
    }

    @Test
    fun `wide captured bases should leave admitted scalar arithmetic available`() {
        val defining = RationalPolynomial(List(13) { index ->
            when (index) {
                0 -> BigFraction.ofLong(-2)
                12 -> BigFraction.ONE
                else -> BigFraction.ZERO
            }
        })
        val base = arithmetic.roots(defining).last()
        val first = arithmetic.evaluate(RationalPolynomial(List(5) { index ->
            if (index == 4) BigFraction.ONE else BigFraction.ZERO
        }), base)
        val second = arithmetic.evaluate(RationalPolynomial(List(9) { index ->
            if (index == 8) BigFraction.ONE else BigFraction.ZERO
        }), base)
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(
            maxDenseCoefficients = 10, maxMatrixCells = 36,
        )))

        val sum = caller.add(first, second)

        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-6, -6, 0, 1), sum))
    }

    @Test
    fun `captured coefficient images should use the evaluating caller`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val value = arithmetic.roots(RationalPolynomial.of(-4, 0, 0, 1)).single()
        val relation = polynomial.subtract(Polynomial.variable(1), polynomial.power(Polynomial.variable(0), 2))
        var cancelled = false
        val producer = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled },
            limits = PolynomialLimits(maxMatrixCells = 0)))
        val specialized = producer.specialize(relation, 1, mapOf(0 to base))
        cancelled = true

        val result = arithmetic.evaluate(specialized, value)

        assertEquals(0, arithmetic.sign(result))
    }

    @Test
    fun `captured coefficient widths should obey the lifting caller dense limit`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(Polynomial.variable(1), polynomial.power(Polynomial.variable(0), 3))
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to base))
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxDenseCoefficients = 3)))

        val failure = assertFailsWith<PolynomialResourceLimit> { limited.roots(specialized) }

        assertEquals(PolynomialResource.DENSE_COEFFICIENTS, failure.resource)
    }

    @Test
    fun `rational shared coefficients should lift without elimination matrices`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2),
            polynomial.power(Polynomial.variable(0), 2))
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))
        val specialized = limited.specialize(relation, 1, mapOf(0 to base))

        val roots = limited.roots(specialized)

        assertEquals(2, roots.size)
        assertEquals(0, arithmetic.compare(roots[0], arithmetic.negate(base)))
        assertEquals(0, arithmetic.compare(roots[1], base))
    }

    @Test
    fun `shared coefficient conjugates should retain only the selected quadratic roots`() {
        val bases = arithmetic.roots(RationalPolynomial.of(-2, 0, 1))
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val relation = polynomial.add(polynomial.add(polynomial.power(y, 2), polynomial.multiply(x, y)), x)

        val families = bases.map { arithmetic.roots(arithmetic.specialize(relation, 1, mapOf(0 to it))) }

        assertEquals(listOf(2, 0), families.map { it.size })
        for (root in families.first()) {
            assertEquals(0, arithmetic.sign(arithmetic.evaluate(relation, mapOf(0 to bases.first(), 1 to root))))
        }
    }

    @Test
    fun `shared coefficient lifting should retain rational and repeated irrational roots once`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = Polynomial.variable(1)
        val rationalFactor = polynomial.subtract(y, Polynomial.ONE)
        val irrationalFactor = polynomial.subtract(y, Polynomial.variable(0))
        val relation = polynomial.multiply(polynomial.power(rationalFactor, 2), polynomial.power(irrationalFactor, 2))

        val roots = arithmetic.roots(arithmetic.specialize(relation, 1, mapOf(0 to base)))

        assertEquals(2, roots.size)
        assertEquals(0, arithmetic.compare(roots[0], arithmetic.rational(BigFraction.ONE)))
        assertEquals(0, arithmetic.compare(roots[1], base))
    }

    @Test
    fun `shared coefficient lifting should exclude null unselected conjugates`() {
        val base = arithmetic.roots(RationalPolynomial.of(0, -2, 0, 1)).last()
        val relation = polynomial.multiply(Polynomial.variable(0),
            polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.ONE))

        val roots = arithmetic.roots(arithmetic.specialize(relation, 1, mapOf(0 to base)))

        assertEquals(2, roots.size)
        assertEquals(0, arithmetic.compare(roots[0], arithmetic.rational(BigFraction.MINUS_ONE)))
        assertEquals(0, arithmetic.compare(roots[1], arithmetic.rational(BigFraction.ONE)))
    }

    @Test
    fun `shared coefficient division should exclude factors where its divisor vanishes`() {
        val bases = arithmetic.roots(RationalPolynomial.of(6, 0, -5, 0, 1))
        val base = bases[2]
        val x = Polynomial.variable(0)
        val leading = polynomial.subtract(polynomial.power(x, 2), Polynomial.constant(BigFraction.ofLong(3)))
        val relation = polynomial.subtract(polynomial.multiply(leading, Polynomial.variable(1)), x)

        val roots = arithmetic.roots(arithmetic.specialize(relation, 1, mapOf(0 to base)))

        assertEquals(1, roots.size)
        assertEquals(0, arithmetic.compare(roots.single(), arithmetic.negate(base)))
    }

    @Test
    fun `shared coefficient zero tests should retain the selected defining factor`() {
        val base = arithmetic.roots(RationalPolynomial.of(6, 0, -5, 0, 1))[2]
        val x = Polynomial.variable(0)
        val y = Polynomial.variable(1)
        val zero = polynomial.subtract(polynomial.power(x, 2), Polynomial.constant(BigFraction.ofLong(2)))
        val relation = polynomial.subtract(polynomial.add(polynomial.power(y, 2), polynomial.multiply(zero, y)), x)

        val roots = arithmetic.roots(arithmetic.specialize(relation, 1, mapOf(0 to base)))

        assertEquals(2, roots.size)
        for (root in roots) assertEquals(0, arithmetic.compare(arithmetic.power(root, 2), base))
    }

    @Test
    fun `shared specialization should capture rational substitutions and its original base`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val x = Polynomial.variable(0)
        val relation = polynomial.subtract(Polynomial.variable(2), polynomial.multiply(x, Polynomial.variable(1)))
        val coordinates = mutableMapOf(0 to base, 1 to arithmetic.rational(BigFraction.ofLong(3)))
        val specialized = arithmetic.specialize(relation, 2, coordinates)
        coordinates[0] = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        coordinates[1] = arithmetic.rational(BigFraction.ofLong(4))

        val roots = arithmetic.roots(specialized)

        assertEquals(1, roots.size)
        assertEquals(0, arithmetic.compare(roots.single(), arithmetic.evaluate(RationalPolynomial.of(0, 3), base)))
    }

    @Test
    fun `captured shared specialization should obey the lifting caller matrix limit`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.variable(0))
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to base))
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val failure = assertFailsWith<PolynomialResourceLimit> { limited.roots(specialized) }

        assertEquals(PolynomialResource.MATRIX_CELLS, failure.resource)
    }

    @Test
    fun `completed shared lifting should still obey caller cancellation`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.variable(0))
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to base))
        var cancelled = false
        val limited = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled }))
        limited.roots(specialized)
        cancelled = true

        assertFailsWith<PolynomialInterrupted> { limited.roots(specialized) }
    }

    @Test
    fun `specializing across distinct irrational coordinates should preserve a common field`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val vx = Polynomial.variable(0)
        val vy = Polynomial.variable(1)
        val vz = Polynomial.variable(2)
        val linearCoeff = polynomial.add(
            polynomial.add(Polynomial.ONE, polynomial.add(vx, vy)),
            polynomial.multiply(vx, vy),
        )
        val constantCoeff = polynomial.add(
            polynomial.add(vx, vy),
            polynomial.multiply(polynomial.power(vx, 2), vy),
        )
        val relation = polynomial.add(
            polynomial.subtract(polynomial.power(vz, 2), polynomial.multiply(linearCoeff, vz)),
            constantCoeff,
        )
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 49)))

        val roots = limited.roots(limited.specialize(relation, 2, mapOf(0 to x, 1 to y)))

        assertEquals(2, roots.size)
        for (root in roots) {
            assertEquals(0, limited.signAt(relation, mapOf(0 to x, 1 to y, 2 to root)))
        }
    }

    @Test
    fun `specializing above a quadratic lifted root should reuse the lifted field`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val liftPoly = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.variable(0))
        val y = arithmetic.roots(arithmetic.specialize(liftPoly, 1, mapOf(0 to x))).last()
        val vx = Polynomial.variable(0)
        val vy = Polynomial.variable(1)
        val target = polynomial.add(polynomial.add(vx, vy), polynomial.multiply(vx, vy))
        val relation = polynomial.subtract(Polynomial.variable(2), target)
        val limited = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 49)))

        val root = limited.roots(limited.specialize(relation, 2, mapOf(0 to x, 1 to y))).single()

        assertEquals(0, arithmetic.signAt(relation, mapOf(0 to x, 1 to y, 2 to root)))
    }

    @Test
    fun `shared extension evaluation should power high exponents logarithmically`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val r = arithmetic.rational(BigFraction.ONE)
        val highRationalPower = Polynomial.of(
            listOf(
                PolynomialTerm(Monomial.of(mapOf(0 to 1)), BigFraction.ONE),
                PolynomialTerm(Monomial.of(mapOf(1 to 1)), BigFraction.ONE),
                PolynomialTerm(Monomial.of(mapOf(2 to 1_000_000_000)), BigFraction.ONE),
            ),
        )
        val relation = polynomial.subtract(Polynomial.variable(3), highRationalPower)
        val budget = ArithmeticBudget(ExecutionControl.Never, 200_000)
        val bounded = AlgebraicArithmetic(PolynomialArithmetic(budget))

        val root = bounded.roots(bounded.specialize(relation, 3, mapOf(0 to x, 1 to y, 2 to r))).single()

        assertEquals(0, arithmetic.compare(root, arithmetic.add(arithmetic.add(x, y), r)))
    }
}
