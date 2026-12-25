package com.eignex.klause.arithmetic.transcendental

import com.eignex.klause.util.ArithmeticBudget
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class TranscendentalArithmeticTest {
    @Test
    fun `special values should have point enclosures`() {
        val arithmetic = TranscendentalArithmetic()
        val zero = RationalEnclosure.point(q(0))

        assertEquals(RationalEnclosure.point(q(1)), arithmetic.exp(zero, 4))
        assertEquals(zero, arithmetic.log(RationalEnclosure.point(q(1)), 4))
        assertEquals(zero, arithmetic.sin(zero, 4))
        assertEquals(RationalEnclosure.point(q(1)), arithmetic.cos(zero, 4))
    }

    @Test
    fun `exponential refinement should lie inside exact coarse bounds`() {
        val arithmetic = TranscendentalArithmetic()
        val input = RationalEnclosure.point(q(1))

        val coarse = arithmetic.exp(input, 2)
        val refined = arithmetic.exp(input, 8)

        assertTrue(q(2) < refined.lower && refined.upper < q(3))
        assertTrue(coarse.lower <= refined.lower && refined.upper <= coarse.upper)
        assertTrue(refined.lower < refined.upper)
    }

    @Test
    fun `negative exponential reduction should preserve reciprocal bounds`() {
        val arithmetic = TranscendentalArithmetic()
        val positive = arithmetic.exp(RationalEnclosure.point(q(8)), 4)

        val negative = arithmetic.exp(RationalEnclosure.point(q(-8)), 4)

        assertEquals(arithmetic.reciprocal(positive), negative)
    }

    @Test
    fun `log scale reduction should preserve rational bounds near zero`() {
        val arithmetic = TranscendentalArithmetic()
        val input = RationalEnclosure.point(q(1) * q(256).reciprocal())

        val result = arithmetic.log(input, 6)

        assertTrue(q(-6) < result.lower && result.upper < q(-5))
    }

    @Test
    fun `log should refuse nonpositive and crossing domains`() {
        val arithmetic = TranscendentalArithmetic()

        assertFailsWith<IllegalArgumentException> { arithmetic.log(RationalEnclosure.point(q(0)), 4) }
        assertFailsWith<IllegalArgumentException> { arithmetic.log(RationalEnclosure(q(-1), q(1)), 4) }
    }

    @Test
    fun `pi enclosure should refine without floating constants`() {
        val arithmetic = TranscendentalArithmetic()
        val coarse = arithmetic.pi(2)

        val refined = arithmetic.pi(8)

        assertTrue(q(3) < refined.lower && refined.upper < q(22) * q(7).reciprocal())
        assertTrue(coarse.lower <= refined.lower && refined.upper <= coarse.upper)
    }

    @Test
    fun `arctangent should enclose a negative argument beyond unit magnitude`() {
        val arithmetic = TranscendentalArithmetic()
        val argument = RationalEnclosure.point(q(-2))

        val enclosure = arithmetic.atan(argument, 8)

        assertTrue(q(-111) * q(100).reciprocal() < enclosure.lower)
        assertTrue(enclosure.upper < q(-11) * q(10).reciprocal())
    }

    @Test
    fun `arctangent should retain the sign of a very small positive argument`() {
        val arithmetic = TranscendentalArithmetic(compactArctangentEnclosure = true)
        val argument = arithmetic.dyadicGrid(-1300)

        val result = arithmetic.atan(RationalEnclosure.point(argument), 16)

        assertTrue(result.lower > BigFraction.ZERO && result.upper < argument)
    }

    @Test
    fun `inverse sine should enclose the principal half input angle`() {
        val arithmetic = TranscendentalArithmetic()
        val argument = RationalEnclosure.point(q(2).reciprocal())

        val enclosure = arithmetic.asin(argument, 8)

        assertTrue(q(52) * q(100).reciprocal() < enclosure.lower)
        assertTrue(enclosure.upper < q(53) * q(100).reciprocal())
    }

    @Test
    fun `range reduction should prove a large argument has negative sine`() {
        val arithmetic = TranscendentalArithmetic()

        val result = arithmetic.sin(RationalEnclosure.point(q(100)), 12)

        assertTrue(result.lower < q(0) && result.upper < q(0))
    }

    @Test
    fun `trigonometric boxes should keep interior extrema`() {
        val arithmetic = TranscendentalArithmetic()

        val result = arithmetic.cos(RationalEnclosure(q(-1), q(1)), 4)

        assertTrue(result.contains(q(1)))
    }

    @Test
    fun `strict rational separation should not collapse a near zero sine`() {
        val arithmetic = TranscendentalArithmetic()
        val input = q(1) * q(1000000).reciprocal()

        val result = arithmetic.sin(RationalEnclosure.point(input), 6)

        assertTrue(result.lower > q(0) && result.upper <= input + input)
        assertTrue(!result.isPoint)
    }

    @Test
    fun `cancelled arithmetic should publish no enclosure`() {
        val arithmetic = TranscendentalArithmetic(cancellation = ExecutionControl { true })

        assertFailsWith<TranscendentalInterrupted> { arithmetic.exp(RationalEnclosure.point(q(0)), 4) }
    }

    @Test
    fun `work cap should be shared across refinements`() {
        val arithmetic = TranscendentalArithmetic(maximumWork = 2)
        arithmetic.exp(RationalEnclosure.point(q(0)), 4)

        assertFailsWith<TranscendentalResourceLimit> { arithmetic.pi(4) }
    }

    @Test
    fun `division by one admits work before returning a value`() {
        val arithmetic = TranscendentalArithmetic(maximumWork = 1)

        assertEquals(q(3), arithmetic.divide(q(3), q(1)))
        assertFailsWith<TranscendentalResourceLimit> { arithmetic.divide(q(3), q(1)) }
    }

    @Test
    fun `division by one retains the operand representation guard`() {
        val arithmetic = TranscendentalArithmetic(maximumBits = 3)

        assertFailsWith<TranscendentalResourceLimit> { arithmetic.divide(q(3), q(1)) }
    }

    @Test
    fun `default limits should admit dyadic shifts and products above 65536 bits`() {
        val arithmetic = TranscendentalArithmetic()

        val shifted = arithmetic.dyadicGrid(65_536L)
        val half = arithmetic.dyadicGrid(35_000L)
        val product = arithmetic.multiply(half, half)

        assertEquals(65_537, shifted.numeratorBitLength())
        assertEquals(arithmetic.dyadicGrid(70_000L), product)
    }

    @Test
    fun `wide transcendental operands should stop on caller work before growing beyond budget`() {
        val gridBudget = ArithmeticBudget(ExecutionControl.Never, 200L)
        val gridArithmetic = TranscendentalArithmetic(gridBudget)

        assertFailsWith<TranscendentalInterrupted> { gridArithmetic.dyadicGrid(1_000_000L) }
        assertEquals(200L, gridBudget.spent)

        val wide = TranscendentalArithmetic().dyadicGrid(40_000L)
        val productBudget = ArithmeticBudget(ExecutionControl.Never, 200L)
        val productArithmetic = TranscendentalArithmetic(productBudget)

        assertFailsWith<TranscendentalInterrupted> { productArithmetic.multiply(wide, wide) }
        assertEquals(200L, productBudget.spent)
    }

    @Test
    fun `wide transcendental operations should complete when caller budget funds their width`() {
        val budget = ArithmeticBudget(ExecutionControl.Never, 10_000L)
        val funded = TranscendentalArithmetic(budget)

        val half = funded.dyadicGrid(35_000L)
        val product = funded.multiply(half, half)

        assertEquals(TranscendentalArithmetic().dyadicGrid(70_000L), product)
        assertTrue(budget.spent > 0L)
    }

    @Test
    fun `representation cap should decline before a large squaring`() {
        val arithmetic = TranscendentalArithmetic(maximumBits = 32)

        assertFailsWith<TranscendentalResourceLimit> { arithmetic.exp(RationalEnclosure.point(q(100)), 4) }
    }

    private fun q(value: Long): BigFraction = BigFraction.ofLong(value)
}
