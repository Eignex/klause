package com.eignex.klause.arithmetic.real

import com.eignex.klause.arithmetic.polynomial.AlgebraicArithmetic
import com.eignex.klause.arithmetic.polynomial.PolynomialArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.arithmetic.transcendental.TranscendentalInterrupted
import com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit
import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExactRealExpression
import com.eignex.klause.util.ExactRealFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.RationalPolynomial
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExactRealArithmeticTest {
    @Test
    fun `log of two should retain a symbolic authoritative value`() {
        val arithmetic = arithmetic()

        val value = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))

        assertNull(value.algebraic)
        assertEquals(ExactRealFunction.LOG, (value.expression as ExactRealExpression.Function).function)
        assertEquals(1, arithmetic.compare(value, arithmetic.rational(q(0))))
    }

    @Test
    fun `inverse functions should preserve the original exact scalar`() {
        val arithmetic = arithmetic()
        val original = arithmetic.rational(q(2))
        val logarithm = arithmetic.function(ExactRealFunction.LOG, original)

        val reconstructed = arithmetic.function(ExactRealFunction.EXP, logarithm)

        assertEquals(0, arithmetic.compare(original, reconstructed))
    }

    @Test
    fun `fractional log multiples should not be treated as integral powers`() {
        val arithmetic = arithmetic()
        val logarithm = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))
        val multiple = arithmetic.multiply(listOf(arithmetic.rational(q(2).reciprocal()), logarithm))

        val reconstructed = arithmetic.function(ExactRealFunction.EXP, multiple)

        assertNull(reconstructed.rational)
    }

    @Test
    fun `integral log powers above 65536 bits should complete without a fixed bit cap`() {
        val arithmetic = arithmetic()
        val logarithm = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))
        val multiple = arithmetic.multiply(listOf(arithmetic.rational(q(70_000)), logarithm))

        val reconstructed = arithmetic.function(ExactRealFunction.EXP, multiple)

        assertEquals(70_001, reconstructed.rational?.numeratorBitLength())
    }

    @Test
    fun `integral log powers should stop on caller work before growing a wide value`() {
        val budget = ArithmeticBudget(ExecutionControl.Never, 500L)
        val arithmetic = ExactRealArithmetic(
            TranscendentalArithmetic(budget),
            AlgebraicArithmetic(PolynomialArithmetic(budget)),
        )
        val logarithm = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))
        val multiple = arithmetic.multiply(listOf(arithmetic.rational(q(1_000_000)), logarithm))

        assertFailsWith<TranscendentalInterrupted> {
            arithmetic.function(ExactRealFunction.EXP, multiple)
        }
    }

    @Test
    fun `integral log powers should respect coefficient resources before allocation`() {
        val arithmetic = ExactRealArithmetic(TranscendentalArithmetic(maximumBits = 64), AlgebraicArithmetic())
        val logarithm = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))
        val multiple = arithmetic.multiply(listOf(arithmetic.rational(q(1000000000)), logarithm))

        assertFailsWith<TranscendentalResourceLimit> {
            arithmetic.function(ExactRealFunction.EXP, multiple)
        }
    }

    @Test
    fun `logarithm of exponential should have the exact original negative value`() {
        val arithmetic = arithmetic()
        val original = arithmetic.rational(q(-8))
        val exponential = arithmetic.function(ExactRealFunction.EXP, original)

        val reconstructed = arithmetic.function(ExactRealFunction.LOG, exponential)

        assertEquals(q(-8), reconstructed.rational)
    }

    @Test
    fun `logarithm should reject an invalid exact domain`() {
        val arithmetic = arithmetic()

        assertFailsWith<RealDomainInvalid> {
            arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(0)))
        }
    }

    @Test
    fun `trigonometric identity should be checked symbolically`() {
        val arithmetic = arithmetic()
        val x = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val sine = arithmetic.power(arithmetic.function(ExactRealFunction.SIN, x), 2)
        val cosine = arithmetic.power(arithmetic.function(ExactRealFunction.COS, x), 2)

        val sum = arithmetic.add(listOf(sine, cosine))

        assertEquals(q(1), sum.rational)
    }

    @Test
    fun `symbolic cancellation should retain exact zero`() {
        val arithmetic = arithmetic()
        val value = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))

        val difference = arithmetic.add(listOf(value, arithmetic.negate(value)))

        assertEquals(q(0), difference.rational)
    }

    @Test
    fun `a constant multiple of a sum should equal the sum of the multiples`() {
        val arithmetic = arithmetic()
        val value = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val two = arithmetic.rational(q(2))
        val product = arithmetic.multiply(listOf(two, arithmetic.add(listOf(value, arithmetic.rational(q(1))))))
        val sum = arithmetic.add(listOf(arithmetic.multiply(listOf(two, value)), two))

        assertEquals(0, arithmetic.compare(product, sum, maximumTerms = 4))
    }

    @Test
    fun `rational multiples of pi should retain exact special values`() {
        val arithmetic = arithmetic()
        val halfPi = arithmetic.multiply(listOf(arithmetic.rational(q(1) * q(2).reciprocal()), arithmetic.pi()))

        val sine = arithmetic.function(ExactRealFunction.SIN, halfPi)
        val cosine = arithmetic.function(ExactRealFunction.COS, halfPi)

        assertEquals(q(1), sine.rational)
        assertEquals(q(0), cosine.rational)
    }

    @Test
    fun `algebraic leaves should preserve their exact polynomial coordinate`() {
        val arithmetic = arithmetic()
        val root = arithmetic.algebraic.roots(RationalPolynomial(listOf(q(-2), q(0), q(1)))).last()

        val value = arithmetic.scalar(root)

        assertTrue(value.algebraic === root)
        assertEquals(q(2), arithmetic.power(value, 2).rational)
    }

    @Test
    fun `insufficient interval refinement should give no equality verdict`() {
        val arithmetic = arithmetic()
        val exponential = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val interval = arithmetic.enclose(exponential, 4)
        val midpoint = (interval.lower + interval.upper) * q(2).reciprocal()

        val comparison = arithmetic.compare(exponential, arithmetic.rational(midpoint), maximumTerms = 4)

        assertNull(comparison)
    }

    @Test
    fun `arctangent should preserve close argument order near its upper limit`() {
        val arithmetic = arithmetic()
        val lower = arithmetic.function(ExactRealFunction.ATAN, arithmetic.rational(q(1_000_000_000_000L)))
        val upper = arithmetic.function(ExactRealFunction.ATAN, arithmetic.rational(q(1_000_000_000_001L)))

        val comparison = arithmetic.compare(lower, upper)

        assertEquals(-1, comparison)
    }

    @Test
    fun `arctangent at zero should retain its rational coordinate`() {
        val arithmetic = arithmetic()
        val argument = arithmetic.rational(q(0))

        val value = arithmetic.function(ExactRealFunction.ATAN, argument)

        assertEquals(q(0), value.rational)
    }

    @Test
    fun `inverse cosine near one should compare strictly above zero`() {
        val arithmetic = arithmetic()
        val scale = requireNotNull(arithmetic.power(arithmetic.rational(q(10)), 60).rational)
        val argument = arithmetic.rational(q(1) + scale.reciprocal().negated())
        val angle = arithmetic.function(ExactRealFunction.ACOS, argument)

        val comparison = arithmetic.compare(arithmetic.rational(q(0)), angle)

        assertEquals(-1, comparison)
    }

    @Test
    fun `comparison should refine beyond thirty two terms to separate close values`() {
        val arithmetic = arithmetic()
        val exponential = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val denominator = parseBigInt("1" + "0".repeat(60))
        val below = arithmetic.rational(
            BigFraction.of(
                parseBigInt("2718281828459045235360287471352662497757247093699959574966967"),
                denominator,
            ),
        )
        val above = arithmetic.rational(
            BigFraction.of(
                parseBigInt("2718281828459045235360287471352662497757247093699959574966968"),
                denominator,
            ),
        )

        assertEquals(1, arithmetic.compare(exponential, below))
        assertEquals(-1, arithmetic.compare(exponential, above))
    }

    @Test
    fun `equal expressions under algebraic rearrangement should compare equal symbolically`() {
        val arithmetic = arithmetic()
        val exp1 = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val log2 = arithmetic.function(ExactRealFunction.LOG, arithmetic.rational(q(2)))
        val root2 = arithmetic.scalar(arithmetic.algebraic.roots(RationalPolynomial(listOf(q(-2), q(0), q(1)))).last())
        val sinSq = arithmetic.power(arithmetic.function(ExactRealFunction.SIN, arithmetic.rational(q(1))), 2)
        val cosSq = arithmetic.power(arithmetic.function(ExactRealFunction.COS, arithmetic.rational(q(1))), 2)

        assertEquals(0, arithmetic.compare(arithmetic.add(listOf(exp1, log2)), arithmetic.add(listOf(log2, exp1))))
        assertEquals(0, arithmetic.compare(
            arithmetic.multiply(listOf(exp1, log2)),
            arithmetic.multiply(listOf(log2, exp1)),
        ))
        assertEquals(0, arithmetic.compare(
            arithmetic.add(listOf(exp1, exp1)),
            arithmetic.multiply(listOf(arithmetic.rational(q(2)), exp1)),
        ))
        assertEquals(0, arithmetic.compare(
            arithmetic.add(listOf(arithmetic.multiply(listOf(root2, exp1)), arithmetic.rational(q(1)))),
            arithmetic.add(listOf(arithmetic.rational(q(1)), arithmetic.multiply(listOf(root2, exp1)))),
        ))
        assertEquals(
            0,
            arithmetic.compare(sinSq, arithmetic.add(listOf(arithmetic.rational(q(1)), arithmetic.negate(cosSq)))),
        )
    }

    @Test
    fun `unrecognized equal values should stop cleanly on cancellation`() {
        val builder = arithmetic()
        val left = builder.function(ExactRealFunction.EXP, builder.rational(q(1)))
        val half = builder.function(ExactRealFunction.EXP, builder.rational(q(2).reciprocal()))
        val right = builder.multiply(listOf(half, half))
        var polls = 0
        val stop = ExecutionControl { ++polls >= 200 }
        val arithmetic = ExactRealArithmetic(
            TranscendentalArithmetic(stop),
            AlgebraicArithmetic(PolynomialArithmetic(stop)),
        )

        assertFailsWith<TranscendentalInterrupted> {
            arithmetic.compare(left, right)
        }
    }

    @Test
    fun `unrecognized equal values should return null at resource limits`() {
        val arithmetic = ExactRealArithmetic(
            TranscendentalArithmetic(maximumWork = 2_000),
            AlgebraicArithmetic(),
        )
        val left = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(1)))
        val half = arithmetic.function(ExactRealFunction.EXP, arithmetic.rational(q(2).reciprocal()))
        val right = arithmetic.multiply(listOf(half, half))

        assertNull(arithmetic.compare(left, right))
    }

    @Test
    fun `deep alternating sums and functions should compare equal iteratively`() {
        val arithmetic = arithmetic()
        val pi = arithmetic.pi()
        var left = pi
        var right = pi
        repeat(3_000) {
            left = arithmetic.add(listOf(arithmetic.function(ExactRealFunction.SIN, left), pi))
            right = arithmetic.add(listOf(pi, arithmetic.function(ExactRealFunction.SIN, right)))
        }

        assertEquals(0, arithmetic.compare(left, right))
    }

    private fun arithmetic(): ExactRealArithmetic = ExactRealArithmetic(
        TranscendentalArithmetic(),
        AlgebraicArithmetic(),
    )

    private fun q(value: Long): BigFraction = BigFraction.ofLong(value)
}
