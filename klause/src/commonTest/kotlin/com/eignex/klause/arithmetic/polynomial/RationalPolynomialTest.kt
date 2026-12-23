package com.eignex.klause.arithmetic.polynomial

import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalInterval
import com.eignex.klause.util.RationalPolynomial
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RationalPolynomialTest {
    private val arithmetic = RationalPolynomialArithmetic()

    @Test
    fun `root isolation should finish above the dense coefficient ceiling`() {
        val polynomial = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.MINUS_ONE),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), BigFraction.ONE),
        ))
        val algebraic = AlgebraicArithmetic()

        val roots = algebraic.roots(algebraic.specialize(polynomial, 0, emptyMap()))

        assertEquals(2, roots.size)
        assertEquals(0, algebraic.compare(roots[0], algebraic.rational(BigFraction.MINUS_ONE)))
        assertEquals(0, algebraic.compare(roots[1], algebraic.rational(BigFraction.ONE)))
    }

    @Test
    fun `root isolation should resume its exact sparse Sturm computation`() {
        val low = BigFraction.MINUS_ONE
        val high = BigFraction.ONE
        val polynomial = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, low),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), high),
        ))
        val existing = AlgebraicArithmetic().specialize(polynomial, 0, emptyMap())
        val uninterrupted = ArithmeticBudget(ExecutionControl.Never, 100_000)
        val resumed = ArithmeticBudget(ExecutionControl.Never, 100_000)
        val expected = AlgebraicArithmetic(PolynomialArithmetic(uninterrupted)).roots(existing)
        val algebraic = AlgebraicArithmetic(PolynomialArithmetic(resumed))
        val pending = algebraic.prepareRoots(existing)
        assertNull(pending.next())

        var actual = pending.next()
        while (actual == null) actual = pending.next()

        assertEquals(uninterrupted.spent, resumed.spent)
        assertEquals(expected.map { it.interval }, actual.map { it.interval })
    }

    @Test
    fun `cancelling a suspended sparse isolation should withhold roots`() {
        val polynomial = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.MINUS_ONE),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), BigFraction.ONE),
        ))
        val existing = AlgebraicArithmetic().specialize(polynomial, 0, emptyMap())
        var stop = false
        val algebraic = AlgebraicArithmetic(PolynomialArithmetic(ExecutionControl { stop }))
        val pending = algebraic.prepareRoots(existing)
        assertNull(pending.next())
        stop = true

        assertFailsWith<PolynomialInterrupted> { pending.next() }
    }

    @Test
    fun `sparse isolation should exhaust the same allowance after suspension`() {
        val polynomial = Polynomial.of(listOf(
            PolynomialTerm(Monomial.ONE, BigFraction.MINUS_ONE),
            PolynomialTerm(Monomial.of(mapOf(0 to 65_536)), BigFraction.ONE),
        ))
        val existing = AlgebraicArithmetic().specialize(polynomial, 0, emptyMap())
        val allowance = ArithmeticBudget(ExecutionControl.Never, 200)
        val algebraic = AlgebraicArithmetic(PolynomialArithmetic(allowance))
        val pending = algebraic.prepareRoots(existing)
        assertNull(pending.next())

        assertFailsWith<PolynomialInterrupted> {
            repeat(64) { check(pending.next() == null) }
        }
        assertEquals(200L, allowance.spent)
    }

    @Test
    fun `rational polynomial images should retain exact signed fractional values`() {
        val half = BigFraction.ofLong(2).reciprocal()
        val polynomial = RationalPolynomial(listOf(half, BigFraction.ofLong(3).reciprocal(),
            BigFraction.ofLong(6).reciprocal()))
        val sharedDenominators = RationalPolynomial(listOf(BigFraction.ofLong(6).reciprocal(),
            BigFraction.ofLong(-10).reciprocal(), BigFraction.ofLong(15).reciprocal()))
        for ((source, point, expected) in listOf(
            Triple(polynomial, half, BigFraction.ofLong(17) * BigFraction.ofLong(24).reciprocal()),
            Triple(polynomial, half.negated(), BigFraction.ofLong(3) * BigFraction.ofLong(8).reciprocal()),
            Triple(sharedDenominators, BigFraction.ofLong(3) * half, BigFraction.ofLong(6).reciprocal()),
        )) {
            val result = arithmetic.evaluate(source, point)

            assertEquals(expected, result)
        }
    }

    @Test
    fun `rational polynomial cancellation should return exact zero`() {
        val polynomial = RationalPolynomial(listOf(BigFraction.ofLong(-6).reciprocal(),
            BigFraction.ofLong(7) * BigFraction.ofLong(30).reciprocal(), BigFraction.ofLong(5).reciprocal()))

        val result = arithmetic.evaluate(polynomial, BigFraction.ofLong(2).reciprocal())

        assertEquals(BigFraction.ZERO, result)
    }

    @Test
    fun `owned polynomial images should retain narrow caller admission`() {
        val polynomial = RationalPolynomial.of(-1, 0, 0, 0, 1)
        val caller = RationalPolynomialArithmetic(PolynomialArithmetic(limits = PolynomialLimits(
            maxDenseCoefficients = 1, maxMatrixCells = 0,
        )))

        val result = caller.evaluate(polynomial, BigFraction.ofLong(2).reciprocal())

        assertEquals(BigFraction.ofLong(-15) * BigFraction.ofLong(16).reciprocal(), result)
    }

    @Test
    fun `rational images should observe caller cancellation for every polynomial shape`() {
        val caller = RationalPolynomialArithmetic(PolynomialArithmetic(ExecutionControl { true }))
        for (polynomial in listOf(RationalPolynomial.ZERO, RationalPolynomial.ONE,
            RationalPolynomial.of(-1, 0, 1))
        ) {
            assertFailsWith<PolynomialInterrupted> {
                caller.evaluate(polynomial, BigFraction.ofLong(2).reciprocal())
            }
        }
    }

    @Test
    fun `caller work exhaustion should withhold rational polynomial images`() {
        val polynomial = RationalPolynomial.of(-1, 0, 0, 0, 1)
        var spent = 0L
        val meter = WorkMeter { spent += it }
        val cancellation = object : ExecutionControl() {
            override fun isCancelled(): Boolean = spent >= 3
            override val accounting: WorkMeter get() = meter
        }
        val caller = RationalPolynomialArithmetic(PolynomialArithmetic(cancellation))

        assertFailsWith<PolynomialInterrupted> {
            caller.evaluate(polynomial, BigFraction.ofLong(2).reciprocal())
        }
    }

    @Test
    fun `a modular inverse should multiply back to one`() {
        val modulus = RationalPolynomial(listOf(BigFraction.of(-5, 3), BigFraction.ofLong(2), BigFraction.ZERO,
            BigFraction.of(1, 7), BigFraction.ofLong(-4)))
        val value = RationalPolynomial(listOf(BigFraction.of(3, 2), BigFraction.of(-2, 5), BigFraction.ofLong(6)))

        val inverse = checkNotNull(invert(value, modulus).inverse)

        assertEquals(RationalPolynomial.ONE, arithmetic.multiplyModulo(value, inverse, modulus))
        assertEquals(RationalPolynomial.ONE, arithmetic.divide(arithmetic.multiply(value, inverse), modulus).second)
    }

    @Test
    fun `a zero divisor should expose its factor of the modulus`() {
        val factor = RationalPolynomial.of(-2, 0, 1)
        val modulus = arithmetic.multiply(factor, RationalPolynomial.of(3, 1))
        val value = arithmetic.scale(factor, BigFraction.of(-3, 4))

        val attempt = invert(value, modulus)

        assertNull(attempt.inverse)
        assertEquals(factor, attempt.sharedFactor)
    }

    private fun invert(value: RationalPolynomial, modulus: RationalPolynomial): ModularInverse {
        val pending = arithmetic.prepareModularInverse(value, modulus)
        while (true) pending.next()?.let { return it }
    }

    @Test
    fun `square free decomposition should retain each root multiplicity`() {
        val a = RationalPolynomial.of(-1, 1)
        val b = RationalPolynomial.of(2, 1)
        val polynomial = arithmetic.multiply(
            arithmetic.multiply(a, a),
            arithmetic.multiply(arithmetic.multiply(b, b), b),
        )

        val factors = arithmetic.squareFreeFactors(polynomial)

        assertEquals(listOf(SquareFreeFactor(a, 2), SquareFreeFactor(b, 3)), factors)
    }

    @Test
    fun `isolation should count repeated and rational roots once`() {
        for ((polynomial, expected) in listOf(
            RationalPolynomial.of(0, -1, 0, 1) to 3,
            RationalPolynomial.of(1, -2, 1) to 1,
            RationalPolynomial.of(-2, 0, 1) to 2,
            RationalPolynomial.of(1, 0, 1) to 0,
            RationalPolynomial.of(7) to 0,
        )) {
            val roots = arithmetic.isolate(polynomial)

            assertEquals(expected, roots.size)
            for (root in roots) {
                if (root.isPoint) {
                    assertEquals(BigFraction.ZERO, arithmetic.evaluate(polynomial, root.lower))
                } else {
                    assertEquals(1, arithmetic.countOpen(arithmetic.sturm(polynomial), root))
                }
            }
            assertTrue(roots.zipWithNext().all { (left, right) -> left.upper <= right.lower })
        }
    }

    @Test
    fun `zero polynomial should not masquerade as a finite empty root list`() {
        assertFailsWith<IllegalArgumentException> { arithmetic.isolate(RationalPolynomial.ZERO) }
    }

    @Test
    fun `refinement should preserve an irrational root in a narrower interval`() {
        val polynomial = RationalPolynomial.of(-2, 0, 1)
        val initial = arithmetic.isolate(polynomial).last()

        val refined = arithmetic.refine(polynomial, initial)

        assertTrue(refined.upper - refined.lower < initial.upper - initial.lower)
        assertEquals(1, arithmetic.countOpen(arithmetic.sturm(polynomial), refined))
    }

    @Test
    fun `refinement should narrow a simple root without rebuilding its Sturm chain`() {
        val polynomial = RationalPolynomial.of(1, 0, -10, 0, 1)
        val initial = arithmetic.isolate(polynomial).last()
        val budget = ArithmeticBudget(ExecutionControl.Never, 150)
        val counted = RationalPolynomialArithmetic(PolynomialArithmetic(budget))

        val refined = counted.refine(polynomial, initial)

        assertTrue(refined.upper - refined.lower < initial.upper - initial.lower)
        assertEquals(1, arithmetic.countOpen(arithmetic.sturm(polynomial), refined))
    }

    @Test
    fun `primitive Sturm counting should preserve exact real root counts on fractional polynomials`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val fifth = BigFraction.ofLong(5).reciprocal()
        val polynomial = RationalPolynomial(
            listOf(fifth, BigFraction.ZERO, BigFraction.ofLong(-10) * fifth, BigFraction.ZERO, third),
        )

        val chain = arithmetic.sturm(polynomial)
        val roots = arithmetic.isolate(polynomial)

        assertEquals(4, arithmetic.realRootCount(chain))
        assertEquals(4, roots.size)
        for (root in roots) {
            assertEquals(1, arithmetic.countOpen(chain, root))
        }
    }

    @Test
    fun `root count should exclude roots on either endpoint`() {
        val polynomial = RationalPolynomial.of(0, -1, 0, 1)

        val count = arithmetic.countOpen(
            arithmetic.sturm(polynomial),
            RationalInterval(BigFraction.MINUS_ONE, BigFraction.ONE),
        )

        assertEquals(1, count)
    }
}
