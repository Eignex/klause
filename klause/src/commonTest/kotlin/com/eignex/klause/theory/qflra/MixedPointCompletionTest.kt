package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.exactColumnLower
import com.eignex.klause.lp.exactColumnUpper
import com.eignex.klause.lp.satisfiesSourceRows
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class MixedPointCompletionTest {
    @Test
    fun `source prefixes should satisfy rows outside the difference fragment`() {
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.ONE.negated()),
                BigFraction.ZERO,
            ),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE.negated(), BigFraction.ONE.negated(), BigFraction.ONE),
                BigFraction.ZERO,
            ),
        )

        val point = assertNotNull(
            completeMixedPoint(
                3,
                1,
                doubleArrayOf(0.5, 0.5, 1.0, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `rational reconstruction of source reals should require exact full row agreement`() {
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1, 2), List(3) { BigFraction.ONE }, BigFraction.ONE),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                List(3) { BigFraction.ONE.negated() },
                BigFraction.ONE.negated(),
            ),
        )

        val point = assertNotNull(
            completeMixedPoint(
                3,
                1,
                doubleArrayOf(1.0 / 3, 1.0 / 3, 1.0 / 3, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `opposite source rows should repair coupled real equalities before full validation`() {
        val third = BigFraction.ofLong(3).reciprocal()
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            ),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            ),
            exactColumnLower(0, third),
            exactColumnUpper(0, third),
            exactColumnLower(1, third),
            exactColumnUpper(1, third),
            ExactRationalInequality(intArrayOf(2), listOf(BigFraction.ONE), BigFraction.ONE, strict = true),
        )

        val point = assertNotNull(
            completeMixedPoint(
                3,
                1,
                doubleArrayOf(1.0 / 3, 1.0 / 3, 0.7, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertEquals(third + third, point[2])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `eliminated source equations should permit strict completion of free real coordinates`() {
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            ),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            ),
            exactColumnLower(1, BigFraction.ZERO),
            exactColumnUpper(1, BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ZERO, strict = true),
            ExactRationalInequality(intArrayOf(2), listOf(BigFraction.ONE), BigFraction.ONE, strict = true),
        )

        val point = assertNotNull(
            completeMixedPoint(
                3,
                1,
                doubleArrayOf(0.0, 0.0, 0.0, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertTrue(point[0] > BigFraction.ZERO && point[0] < BigFraction.ONE)
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `small general residuals should complete under the retained source allowance`() {
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            ),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            ),
            exactColumnLower(1, BigFraction.ZERO), exactColumnUpper(1, BigFraction.ZERO),
            exactColumnLower(2, BigFraction.ZERO), exactColumnUpper(2, BigFraction.ONE),
            exactColumnLower(3, BigFraction.ZERO), exactColumnUpper(3, BigFraction.ONE),
            ExactRationalInequality(
                intArrayOf(2, 3),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE,
                strict = true,
            ),
        )
        val budget = SourceLpBudget()

        val point = assertNotNull(
            completeMixedPoint(
                4,
                1,
                doubleArrayOf(0.0, 0.0, 0.0, 0.0, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, budget, stop)
                },
            ),
        )

        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `repaired equalities should not bypass real inequalities`() {
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            ),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            ),
            exactColumnLower(0, BigFraction.ONE),
            exactColumnUpper(0, BigFraction.ONE),
            exactColumnLower(1, BigFraction.ONE),
            exactColumnUpper(1, BigFraction.ONE),
            ExactRationalInequality(intArrayOf(2), listOf(BigFraction.ONE), BigFraction.ONE, strict = true),
        )

        val point = completeMixedPoint(3, 1, doubleArrayOf(1.0, 1.0, 0.7, 1.0), rows, ExecutionControl.Never)

        assertNull(point)
    }

    @Test
    fun `integer guesses should admit exact strict real completion only after full row checking`() {
        val rows = listOf(
            exactColumnLower(0, BigFraction.ZERO),
            exactColumnUpper(1, BigFraction.ofLong(3)),
            exactColumnLower(2, BigFraction.ONE),
            exactColumnUpper(2, BigFraction.ONE),
            ExactRationalInequality(
                intArrayOf(0, 1, 2),
                listOf(BigFraction.ONE, BigFraction.ONE.negated(), BigFraction.ONE),
                BigFraction.ZERO,
                strict = true,
            ),
        )

        val point = assertNotNull(
            completeMixedPoint(
                2,
                1,
                doubleArrayOf(0.0, 0.0, 1.0),
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertEquals(BigFraction.ONE, point[2])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `oversized intermediate products should withhold an otherwise cancelling guess`() {
        val coefficient = BigFraction.of(BIG_ONE shl 4095, BIG_ONE)
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(1, 2),
                listOf(coefficient, coefficient.negated()),
                BigFraction.ZERO,
            ),
        )

        val point = completeMixedPoint(
            1,
            2,
            doubleArrayOf(0.0, Double.MAX_VALUE, Double.MAX_VALUE),
            rows,
            ExecutionControl.Never,
        )

        assertNull(point)
    }

    @Test
    fun `rounded integers should not escape current branch bounds`() {
        val rows = listOf(exactColumnLower(1, BigFraction.ONE), exactColumnUpper(1, BigFraction.ONE))
        for (value in listOf(1.6, -0.6)) {
            val point = completeMixedPoint(1, 1, doubleArrayOf(0.0, value), rows, ExecutionControl.Never)

            assertNull(point)
        }
    }

    @Test
    fun `invalid non difference residuals should decline the integer guess`() {
        val rows = listOf(
            ExactRationalInequality(
                intArrayOf(0, 1),
                listOf(BigFraction.ONE, BigFraction.ONE),
                BigFraction.ONE,
            ),
        )

        val point = completeMixedPoint(2, 1, doubleArrayOf(2.0, 2.0, 1.0), rows, ExecutionControl.Never)

        assertNull(point)
    }

    @Test
    fun `inconsistent real residuals should not produce a witness`() {
        val rows = listOf(exactColumnLower(0, BigFraction.ONE), exactColumnUpper(0, BigFraction.ZERO))

        val point = completeMixedPoint(1, 1, doubleArrayOf(0.0, 1.0), rows, ExecutionControl.Never)

        assertNull(point)
    }

    @Test
    fun `stopped completion should retain caller work without publishing a point`() {
        var charged = 0L
        val stop = object : ExecutionControl() {
            override fun isCancelled(): Boolean = charged > 0L
            override val accounting: WorkMeter get() = WorkMeter { charged += it }
        }

        val point = completeMixedPoint(1, 1, doubleArrayOf(0.0, 1.0), emptyList(), stop)

        assertNull(point)
        assertTrue(charged > 0L)
    }

    @Test
    fun `integer only completion should accept a rounded candidate satisfying every row`() {
        val rows = listOf(
            exactColumnLower(0, BigFraction.ONE),
            exactColumnLower(1, BigFraction.ofLong(3)),
            ExactRationalInequality(
                intArrayOf(0, 1),
                listOf(BigFraction.ONE, BigFraction.ONE),
                BigFraction.ofLong(4),
            ),
        )

        val point = assertNotNull(
            completeMixedPoint(0, 2, doubleArrayOf(1.0000001, 2.9999999), rows, ExecutionControl.Never),
        )

        assertEquals(listOf(BigFraction.ONE, BigFraction.ofLong(3)), point)
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `integer only completion should reject a rounded candidate violating a row`() {
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ofLong(2)), BigFraction.ONE),
            ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ofLong(-2)), BigFraction.MINUS_ONE),
        )

        val point = completeMixedPoint(0, 1, doubleArrayOf(0.5), rows, ExecutionControl.Never)

        assertNull(point)
    }

    @Test
    fun `sparse equality repair should handle more than 256 real columns`() {
        val realColumns = 320
        val third = BigFraction.ofLong(3).reciprocal()
        val rows = ArrayList<ExactRationalInequality>()
        rows += exactColumnLower(0, third)
        rows += exactColumnUpper(0, third)
        rows += exactColumnLower(1, third)
        rows += exactColumnUpper(1, third)
        for (column in 2 until realColumns) {
            rows += ExactRationalInequality(
                intArrayOf(0, 1, column),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            )
            rows += ExactRationalInequality(
                intArrayOf(0, 1, column),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            )
        }
        rows += ExactRationalInequality(
            intArrayOf(realColumns - 1),
            listOf(BigFraction.ONE),
            BigFraction.ONE,
            strict = true,
        )
        val primal = DoubleArray(realColumns + 1) { index ->
            when {
                index < 2 -> 1.0 / 3.0
                index < realColumns -> 0.7
                else -> 1.0
            }
        }

        val point = assertNotNull(completeMixedPoint(realColumns, 1, primal, rows, ExecutionControl.Never))

        assertEquals(third + third, point[realColumns - 1])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `sparse equality elimination should complete free reals past 256 columns`() {
        val realColumns = 320
        val rows = ArrayList<ExactRationalInequality>()
        rows += exactColumnLower(1, BigFraction.ZERO)
        rows += exactColumnUpper(1, BigFraction.ZERO)
        for (column in 2 until realColumns) {
            rows += ExactRationalInequality(
                intArrayOf(0, 1, column),
                listOf(BigFraction.ONE, BigFraction.ONE, BigFraction.MINUS_ONE),
                BigFraction.ZERO,
            )
            rows += ExactRationalInequality(
                intArrayOf(0, 1, column),
                listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE, BigFraction.ONE),
                BigFraction.ZERO,
            )
        }
        rows += ExactRationalInequality(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ZERO, strict = true)
        rows += ExactRationalInequality(
            intArrayOf(realColumns - 1),
            listOf(BigFraction.ONE),
            BigFraction.ONE,
            strict = true,
        )
        val primal = DoubleArray(realColumns + 1) { if (it == realColumns) 1.0 else 0.0 }

        val point = assertNotNull(
            completeMixedPoint(
                realColumns,
                1,
                primal,
                rows,
                ExecutionControl.Never,
                realCompletion = { columns, residual, stop ->
                    completeMixedRealComponents(columns, residual, SourceLpBudget(), stop)
                },
            ),
        )

        assertTrue(point[0] > BigFraction.ZERO && point[0] < BigFraction.ONE)
        assertEquals(point[0], point[realColumns - 1])
        assertTrue(point.satisfiesSourceRows(rows))
    }

    @Test
    fun `a false residual should yield the integer consequence of the rows it combines`() {
        val one = BigFraction.ONE
        val minus = BigFraction.MINUS_ONE
        // Subtracting the equations leaves 2 * r1 = n, so r1 >= 1 needs n >= 2.
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1, 2, 3), listOf(one, one, one, minus), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1, 2, 3), listOf(minus, minus, minus, one), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1, 2), listOf(one, minus, one), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1, 2), listOf(minus, one, minus), BigFraction.ZERO),
            exactColumnLower(1, one),
            exactColumnUpper(0, BigFraction.ofLong(9)),
        )
        val refuted = ArrayList<RefutedIntegerGuess>()

        val point = completeMixedPoint(
            3, 1, doubleArrayOf(1.0, 1.0, 0.0, 1.0), rows, ExecutionControl.Never, onRefuted = refuted::add,
        )

        assertNull(point)
        val guess = refuted.single()
        assertEquals(listOf(3), guess.consequence.columns.toList())
        val threshold = guess.consequence.rhs * guess.consequence.coefficients.single().reciprocal()
        assertTrue(guess.consequence.coefficients.single() < BigFraction.ZERO)
        assertEquals(BigFraction.ofLong(2), threshold)
        assertTrue(5 !in guess.sourceRows)
    }

    @Test
    fun `contradictory equalities should yield an integer consequence without a residual point query`() {
        val one = BigFraction.ONE
        val minus = BigFraction.MINUS_ONE
        val two = BigFraction.ofLong(2)
        val five = BigFraction.ofLong(5)
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1, 2, 3), listOf(one, one, minus, minus), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1, 2, 3), listOf(minus, minus, one, one), BigFraction.ZERO),
            ExactRationalInequality(intArrayOf(0, 1, 2), listOf(two, two, two.negated()), five),
            ExactRationalInequality(intArrayOf(0, 1, 2), listOf(two.negated(), two.negated(), two), five.negated()),
        )
        for (guess in listOf(1L, 4L)) {
            var refuted: RefutedIntegerGuess? = null

            val point = completeMixedPoint(
                3, 1, doubleArrayOf(0.0, 0.0, 0.0, guess.toDouble()), rows, ExecutionControl.Never,
                realCompletion = { _, _, _ -> error("a refuted guess has no real completion") },
                onRefuted = { refuted = it },
            )

            assertNull(point)
            val consequence = assertNotNull(refuted).consequence
            val threshold = consequence.rhs * consequence.coefficients.single().reciprocal()
            assertEquals(five * two.reciprocal(), threshold)
            // A guess below 5/2 is refuted by n >= 5/2, one above by n <= 5/2.
            assertEquals(guess == 4L, consequence.coefficients.single() > BigFraction.ZERO)
        }
    }
}
