package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class AlgebraicArithmeticTest {
    private val polynomial = PolynomialArithmetic()
    private val arithmetic = AlgebraicArithmetic(polynomial)

    @Test
    fun `an exact rational point should exhaust before expanding a large power`() {
        val work = ArithmeticBudget(ExecutionControl.Never, 200)
        val algebraic = AlgebraicArithmetic(PolynomialArithmetic(work))
        val point = algebraic.pointEvaluation(mapOf(0 to algebraic.rational(BigFraction.ofLong(2))))
        val polynomial = Polynomial.of(listOf(
            PolynomialTerm(Monomial.of(mapOf(0 to 1_000_000)), BigFraction.ONE),
        ))

        assertFailsWith<PolynomialInterrupted> { point.signAt(polynomial) }
    }

    @Test
    fun `a sparse remainder enclosure should settle the witness sign before gcd`() {
        assertEquals(1, signOfPowerPlusOneAtSparseRoot(65_537))
    }

    private fun signOfPowerPlusOneAtSparseRoot(degree: Int): Int {
        val defining = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.ofLong(-2)),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), BigFraction.ONE),
        ))
        val root = arithmetic.roots(arithmetic.specialize(defining, 0, emptyMap())).last()
        val checking = AlgebraicArithmetic(PolynomialArithmetic(ArithmeticBudget(ExecutionControl.Never, 200)))
        val positive = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.ONE),
            PolynomialTerm(Monomial.of(mapOf(0 to degree)), BigFraction.ONE),
        ))
        return checking.pointEvaluation(mapOf(0 to root)).signAt(positive)
    }

    @Test
    fun `cancelled wide terms should preserve the retained univariate check`() {
        val x = Monomial.of(mapOf(0 to 65_536))
        val y = Monomial.of(mapOf(1 to 65_536))
        val constant = PolynomialTerm(Monomial.ONE, BigFraction.ofLong(-2))
        val source = Polynomial.of(listOf(
            PolynomialTerm(x, BigFraction.ONE), PolynomialTerm(y, BigFraction.ONE),
            PolynomialTerm(x, BigFraction.MINUS_ONE), constant,
        ))
        val root = arithmetic.roots(arithmetic.specialize(source, 1, emptyMap())).last()
        val checking = AlgebraicArithmetic(PolynomialArithmetic(ArithmeticBudget(ExecutionControl.Never, 200)))

        assertEquals(0, checking.pointEvaluation(mapOf(1 to root)).signAt(source))
    }

    @Test
    fun `unit interval bounds should settle a wide sign before division`() {
        val defining = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.ofLong(-2).reciprocal()),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), BigFraction.ONE),
        ))
        val root = arithmetic.roots(arithmetic.specialize(defining, 0, emptyMap())).last()
        val narrowed = arithmetic.splitAt(root, BigFraction.ONE)
        val checking = AlgebraicArithmetic(PolynomialArithmetic(ArithmeticBudget(ExecutionControl.Never, 200)))
        val positive = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.ONE),
            PolynomialTerm(Monomial.of(mapOf(0 to 100_000_000)), BigFraction.ONE),
        ))

        assertEquals(1, checking.pointEvaluation(mapOf(0 to narrowed)).signAt(positive))
    }

    @Test
    fun `even point powers should retain negative enclosures across zero`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val value = AlgebraicReal(base.definingPolynomial, base.rootIndex,
            RationalInterval(BigFraction.ofLong(-2), BigFraction.ofLong(2)))
        val source = polynomial.negate(polynomial.add(Polynomial.ONE, polynomial.power(Polynomial.variable(0), 2)))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(source, mapOf(0 to value))

        assertEquals(-1, sign)
    }

    @Test
    fun `odd negative coordinate powers should preserve their order`() {
        val coordinates = mapOf(
            0 to arithmetic.refine(arithmetic.roots(RationalPolynomial.of(2, 0, 0, 1)).single()),
            1 to arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last(),
        )
        val source = polynomial.subtract(polynomial.subtract(polynomial.power(Polynomial.variable(0), 5),
            Polynomial.variable(1)), Polynomial.ONE)
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(source, coordinates)

        assertEquals(-1, sign)
    }

    @Test
    fun `point signs should retain exact zero when enclosures overlap`() {
        val value = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val source = polynomial.subtract(Polynomial.variable(0), Polynomial.variable(1))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(source, mapOf(0 to value, 1 to value))

        assertEquals(0, sign)
    }

    @Test
    fun `point signs should not treat an enclosure touching zero as zero`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val value = AlgebraicReal(base.definingPolynomial, base.rootIndex,
            RationalInterval(BigFraction.ZERO, BigFraction.ofLong(2)))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(Polynomial.variable(0), mapOf(0 to value))

        assertEquals(1, sign)
    }

    @Test
    fun `declined point enclosures should retain admitted scalar evaluation`() {
        val value = arithmetic.refine(arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single())
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(
            maxDenseCoefficients = 1, maxMatrixCells = 0,
        )))

        val sign = caller.signAt(Polynomial.variable(0), mapOf(0 to value))

        assertEquals(1, sign)
    }

    @Test
    fun `point sign certificates should retain captured coordinates after map mutation`() {
        val coordinates = mutableMapOf(0 to arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last())
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))
        val point = caller.pointEvaluation(coordinates)
        val source = polynomial.add(Polynomial.ONE, Polynomial.variable(0))
        coordinates[0] = arithmetic.rational(BigFraction.ofLong(-4))

        val sign = point.signAt(source)

        assertEquals(1, sign)
    }

    @Test
    fun `owned sign certificates should survive producer cancellation`() {
        var cancelled = false
        val producer = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled }))
        val value = producer.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val source = polynomial.add(Polynomial.ONE, Polynomial.variable(0))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))
        cancelled = true

        val sign = caller.signAt(source, mapOf(0 to value))

        assertEquals(1, sign)
    }

    @Test
    fun `algebraic coefficient signs should avoid unrelated scalar images`() {
        val base = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val constant = arithmetic.add(base, arithmetic.rational(BigFraction.ONE))
        val source = arithmetic.polynomial(listOf(constant, arithmetic.rational(BigFraction.ONE)))
        val value = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(source, value)

        assertEquals(1, sign)
    }

    @Test
    fun `algebraic coefficient signs should retain exact zero on a selected root`() {
        val value = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 1)).single()
        val source = arithmetic.polynomial(listOf(arithmetic.negate(value), arithmetic.rational(BigFraction.ONE)))
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxMatrixCells = 0)))

        val sign = caller.signAt(source, value)

        assertEquals(0, sign)
    }

    @Test
    fun `separated univariate signs should retain the caller without wide base division`() {
        val defining = RationalPolynomial(List(13) { index ->
            when (index) {
                0 -> BigFraction.ofLong(-2)
                12 -> BigFraction.ONE
                else -> BigFraction.ZERO
            }
        })
        val value = arithmetic.roots(defining).last()
        val caller = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxDenseCoefficients = 2)))

        val sign = caller.signAt(RationalPolynomial.of(1, 1), value)

        assertEquals(1, sign)
    }

    @Test
    fun `completed root counts should fit negative affine transforms in remaining caller work`() {
        var spent = 0L
        var limit = Long.MAX_VALUE
        val cancellation = ExecutionControl(Cancellation { spent >= limit }, WorkMeter { spent += it })
        val counted = AlgebraicArithmetic(PolynomialArithmetic(cancellation))
        val root = counted.roots(RationalPolynomial.of(-2, 0, 1)).last()
        limit = spent + 64

        val negative = counted.negate(root)

        assertEquals(1, negative.rootIndex)
        assertEquals(-1, arithmetic.sign(negative))
    }

    @Test
    fun `negative affine images should retain root order for distinct defining polynomials`() {
        val first = arithmetic.roots(RationalPolynomial.of(-2, 0, -1, 0, 1)).last()
        val second = arithmetic.roots(RationalPolynomial.of(6, 0, -5, 0, 1)).last()

        val negatives = listOf(first, second).map(arithmetic::negate)

        for (negative in negatives) assertEquals(1, negative.rootIndex)
    }

    @Test
    fun `rational coefficient lifting should return only actual real roots`() {
        val source = RationalPolynomial.of(-2, 0, -1, 0, 1)
        val lifted = arithmetic.polynomial(source.coefficients.map(arithmetic::rational))

        val roots = arithmetic.roots(lifted)

        assertEquals(2, roots.size)
        assertEquals(-1, arithmetic.sign(roots[0]))
        assertEquals(1, arithmetic.sign(roots[1]))
        for (root in roots) assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-2, 0, 1), root))
    }

    @Test
    fun `rational coefficient lifting should retain the caller dense limit`() {
        val source = arithmetic.polynomial(RationalPolynomial.of(-2, 0, 1).coefficients.map(arithmetic::rational))
        val counted = AlgebraicArithmetic(PolynomialArithmetic(limits = PolynomialLimits(maxDenseCoefficients = 2)))

        val failure = assertFailsWith<PolynomialResourceLimit> { counted.roots(source) }

        assertEquals(PolynomialResource.DENSE_COEFFICIENTS, failure.resource)
    }

    @Test
    fun `rational point images should evaluate mixed source monomials exactly`() {
        val source = polynomial.add(
            polynomial.multiply(Polynomial.variable(0), Polynomial.variable(1)),
            polynomial.power(Polynomial.variable(0), 2),
        )
        val point = arithmetic.pointEvaluation(
            mapOf(
                0 to arithmetic.rational(BigFraction.ofLong(3) * BigFraction.ofLong(2).reciprocal()),
                1 to arithmetic.rational(BigFraction.ofLong(5) * BigFraction.ofLong(3).reciprocal()),
            ),
        )

        val value = point.evaluate(source)

        assertEquals(BigFraction.ofLong(19) * BigFraction.ofLong(4).reciprocal(), value.rational)
    }

    @Test
    fun `rational point images should reject unrepresentable constant powers before expansion`() {
        val point = arithmetic.pointEvaluation(mapOf(0 to arithmetic.rational(BigFraction.ofLong(4))))
        val source = Polynomial.of(
            listOf(
                PolynomialTerm(Monomial.of(mapOf(0 to Int.MAX_VALUE)), BigFraction.ONE),
            ),
        )

        val failure = assertFailsWith<PolynomialResourceLimit> { point.evaluate(source) }

        assertEquals(PolynomialResource.DEGREE_OVERFLOW, failure.resource)
    }

    @Test
    fun `point capture should own its original algebraic coordinates`() {
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val other = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val coordinates = mutableMapOf(0 to root)
        val point = arithmetic.pointEvaluation(coordinates)
        val source = polynomial.power(Polynomial.variable(0), 2)
        coordinates[0] = other

        val result = point.evaluate(source)

        assertEquals(BigFraction.ofLong(2), result.rational)
        assertEquals(0, arithmetic.compare(root, point.coordinate(0)))
    }

    @Test
    fun `completed point powers should still obey caller cancellation`() {
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        for (coordinate in listOf(root, arithmetic.rational(BigFraction.ofLong(2)))) {
            var cancelled = false
            val counted = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { cancelled }))
            val point = counted.pointEvaluation(mapOf(0 to coordinate))
            val source = polynomial.power(Polynomial.variable(0), 2)
            point.evaluate(source)
            cancelled = true

            assertFailsWith<PolynomialInterrupted> { point.evaluate(source) }
        }
    }

    @Test
    fun `distinct irrational roots should have exact order and polynomial signs`() {
        val roots = arithmetic.roots(RationalPolynomial.of(-2, 0, 1))

        assertEquals(-1, arithmetic.compare(roots[0], roots[1]))
        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(-2, 0, 1), roots[1]))
        assertEquals(1, arithmetic.signAt(RationalPolynomial.of(-1, 1), roots[1]))
        assertEquals(-1, arithmetic.signAt(RationalPolynomial.of(-2, 1), roots[1]))
    }

    @Test
    fun `rational sector samples should lie strictly between irrational boundaries`() {
        val lower = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val upper = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()

        val sample = arithmetic.rational(arithmetic.sampleBetween(lower, upper))

        assertEquals(-1, arithmetic.compare(lower, sample))
        assertEquals(-1, arithmetic.compare(sample, upper))
    }

    @Test
    fun `unbounded sector samples should lie beyond the finite boundary`() {
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()

        assertEquals(-1, arithmetic.compare(arithmetic.rational(arithmetic.sampleBetween(null, root)), root))
        assertEquals(1, arithmetic.compare(arithmetic.rational(arithmetic.sampleBetween(root, null)), root))
    }

    @Test
    fun `common irrational roots should compare equal across different defining polynomials`() {
        val first = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val second = arithmetic.roots(RationalPolynomial.of(2, -2, -1, 1)).last()

        assertEquals(0, arithmetic.compare(first, second))
    }

    @Test
    fun `different irrational conjugates should sum to exact zero`() {
        val roots = arithmetic.roots(RationalPolynomial.of(-2, 0, 1))

        val sum = arithmetic.add(roots[0], roots[1])

        assertEquals(0, arithmetic.sign(sum))
    }

    @Test
    fun `reciprocal of an irrational value should have exact multiplicative identity`() {
        val root = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()

        val product = arithmetic.multiply(root, arithmetic.reciprocal(root))

        assertEquals(0, arithmetic.compare(product, arithmetic.rational(BigFraction.ONE)))
    }

    @Test
    fun `lifting should isolate exact roots above an irrational coordinate`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.variable(0))
        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to x))

        val roots = arithmetic.roots(specialized)

        assertEquals(2, roots.size)
        for (root in roots) assertEquals(0, arithmetic.compare(arithmetic.power(root, 2), x))
        assertEquals(-1, arithmetic.sign(roots[0]))
        assertEquals(1, arithmetic.sign(roots[1]))
    }

    @Test
    fun `specialization should trim vanished leading coefficients exactly`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val leading = polynomial.subtract(
            polynomial.power(Polynomial.variable(0), 2),
            Polynomial.constant(BigFraction.ofLong(2)),
        )
        val relation = polynomial.add(
            polynomial.multiply(leading, polynomial.power(Polynomial.variable(1), 2)),
            Polynomial.variable(1),
        )

        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to x))

        assertEquals(1, specialized.degree)
        assertEquals(0, arithmetic.sign(arithmetic.roots(specialized).single()))
    }

    @Test
    fun `nullified specialization should remain distinct from an empty root family`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val relation = polynomial.subtract(
            polynomial.power(Polynomial.variable(0), 2),
            Polynomial.constant(BigFraction.ofLong(2)),
        )

        val specialized = arithmetic.specialize(relation, 1, mapOf(0 to x))

        assertTrue(specialized.isZero)
        assertFailsWith<IllegalArgumentException> { arithmetic.roots(specialized) }
    }

    @Test
    fun `lifting should evaluate coefficients from multiple earlier irrational coordinates`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val relation = polynomial.subtract(
            Polynomial.variable(2),
            polynomial.add(Polynomial.variable(0), Polynomial.variable(1)),
        )

        val roots = arithmetic.roots(arithmetic.specialize(relation, 2, mapOf(0 to x, 1 to y)))

        assertEquals(1, roots.size)
        assertEquals(0, arithmetic.compare(roots.single(), arithmetic.add(x, y)))
    }

    @Test
    fun `polynomial evaluation should preserve equality across algebraic coordinates`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = arithmetic.roots(RationalPolynomial.of(-2, 0, 0, 0, 1)).last()
        val relation = polynomial.subtract(polynomial.power(Polynomial.variable(1), 2), Polynomial.variable(0))

        val value = arithmetic.evaluate(relation, mapOf(0 to x, 1 to y))

        assertEquals(0, arithmetic.sign(value))
    }

    @Test
    fun `lifting should remove an unselected zero conjugate of the leading coefficient`() {
        val leading = arithmetic.roots(RationalPolynomial.of(0, -2, 0, 1)).last()
        val relation = arithmetic.polynomial(listOf(arithmetic.rational(BigFraction.MINUS_ONE), leading))

        val roots = arithmetic.roots(relation)

        assertEquals(1, roots.size)
        assertEquals(
            0,
            arithmetic.compare(arithmetic.multiply(leading, roots.single()), arithmetic.rational(BigFraction.ONE)),
        )
    }

    @Test
    fun `negative irrational square target should have no lifted real roots`() {
        val target = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).first()
        val relation = arithmetic.polynomial(
            listOf(
                arithmetic.negate(target),
                arithmetic.rational(BigFraction.ZERO),
                arithmetic.rational(BigFraction.ONE),
            ),
        )

        assertTrue(arithmetic.roots(relation).isEmpty())
    }

    @Test
    fun `owned algebraic metadata should survive mutation of producer coefficients`() {
        val coefficients = mutableListOf(BigFraction.ofLong(-2), BigFraction.ZERO, BigFraction.ONE)
        val value = arithmetic.roots(RationalPolynomial(coefficients)).last()

        coefficients[0] = BigFraction.ZERO

        assertEquals(BigFraction.ofLong(-2), value.definingCoefficients[0])
        assertEquals(2, value.rootIndex)
        assertTrue(value.lowerBound < value.upperBound)
    }

    @Test
    fun `mixed root signs should be exact for coordinates of different degrees`() {
        val x = arithmetic.roots(RationalPolynomial.of(-1, -1, 0, 1)).single()
        val y = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()
        val vx = Polynomial.variable(0)
        val vy = Polynomial.variable(1)
        val cubic = polynomial.subtract(polynomial.subtract(polynomial.power(vx, 3), vx), Polynomial.ONE)
        val quadratic = polynomial.subtract(polynomial.power(vy, 2), Polynomial.constant(BigFraction.ofLong(3)))
        val vanishing = polynomial.add(polynomial.multiply(cubic, vy), polynomial.multiply(quadratic, vx))
        val nudged = polynomial.add(vanishing, Polynomial.constant(BigFraction.of(1, 1_000_000_000_000)))
        val point = mapOf(0 to x, 1 to y)

        assertEquals(0, arithmetic.signAt(vanishing, point))
        assertEquals(1, arithmetic.signAt(nudged, point))
        assertEquals(-1, arithmetic.signAt(polynomial.negate(nudged), point))
    }

    @Test
    fun `enclosure root selection should retain exact root index across multiple real roots`() {
        val x = arithmetic.roots(RationalPolynomial.of(-2, 0, 1)).last()
        val y = arithmetic.roots(RationalPolynomial.of(-3, 0, 1)).last()

        val sum = arithmetic.add(x, y)
        val diff = arithmetic.subtract(y, x)

        assertEquals(4, sum.rootIndex)
        assertEquals(3, diff.rootIndex)
        assertEquals(1, arithmetic.compare(sum, diff))
        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(1, 0, -10, 0, 1), sum))
        assertEquals(0, arithmetic.signAt(RationalPolynomial.of(1, 0, -10, 0, 1), diff))
    }
}
