package com.eignex.klause.lp

import com.eignex.klause.ir.ExactComparison
import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals

class IntegerRowRoundingTest {
    // The sides `lower <= x0 - 2 x1 <= upper` left by rounding `coefficient * (x0 - 2 x1) op bound`.
    private fun sides(
        coefficient: BigFraction,
        op: LinearOp,
        bound: BigFraction,
        strict: Boolean = false,
        direction: LinearOp? = null,
    ): Pair<BigFraction?, BigFraction?> {
        val terms = ExactOrderedTerms(intArrayOf(0, 1), listOf(coefficient, coefficient * BigFraction.ofLong(-2L)))
        val rows = ArrayList<ExactRationalInequality>()
        IntegerRowRounding(terms).rowsInto(rows, ExactComparison(terms, bound, op, strict, hasReals = false), direction)
        val (upper, lower) = rows.partition { it.coefficients.first() == BigFraction.ONE }
        return lower.singleOrNull()?.rhs?.negated() to upper.singleOrNull()?.rhs
    }

    private fun int(value: Long) = BigFraction.ofLong(value)

    @Test
    fun `sides between multiples of the common factor should move inward`() {
        val half = BigFraction.of(BIG_ONE, bigIntOf(2))

        assertEquals(null to int(1), sides(int(3), LinearOp.LE, int(5)))
        assertEquals(int(2) to null, sides(int(3), LinearOp.GE, int(5)))
        assertEquals(null to int(3), sides(half, LinearOp.LE, BigFraction.of(bigIntOf(7), bigIntOf(4))))
    }

    @Test
    fun `strict sides should exclude a multiple they touch`() {
        assertEquals(null to int(1), sides(int(3), LinearOp.LE, int(6), strict = true))
        assertEquals(int(3) to null, sides(int(3), LinearOp.GE, int(6), strict = true))
    }

    @Test
    fun `an equality the common factor does not divide should leave crossed sides`() {
        assertEquals(int(2) to int(1), sides(int(3), LinearOp.EQ, int(5)))
    }

    @Test
    fun `a disequality should exclude only a multiple of the common factor`() {
        assertEquals(null to int(1), sides(int(3), LinearOp.NE, int(6), direction = LinearOp.LE))
        assertEquals(int(3) to null, sides(int(3), LinearOp.NE, int(6), direction = LinearOp.GE))
        assertEquals(null to int(1), sides(int(3), LinearOp.NE, int(5), direction = LinearOp.LE))
    }
}
