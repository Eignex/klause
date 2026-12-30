package com.eignex.klause.solver.objective

import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.boolProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.solution.Assignment
import com.eignex.klause.solution.Sample
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull

class ObjectiveTest {
    @Test
    fun `objective should not be changed through coefficient buffers`() {
        val bools = longArrayOf(2)
        val ints = longArrayOf(3)
        val reals = doubleArrayOf(4.0)
        val objective = LinearObjective(bools, ints, constant = 1, realCoefficients = reals)
        val sample = Sample(booleanArrayOf(true), longArrayOf(5), doubleArrayOf(0.5))
        val copied = objective.copy()

        bools[0] = 0
        ints[0] = 0
        reals[0] = 0.0
        objective.boolWeights[0] = 0
        objective.intCoefficients[0] = 0
        objective.realCoefficients[0] = 0.0
        val (booleanCoefficients, integerCoefficients) = copied
        val realCoefficients = copied.component4()
        booleanCoefficients[0] = 0
        integerCoefficients[0] = 0
        realCoefficients[0] = 0.0

        assertEquals(BigFraction.ofLong(20), objective.evaluateExact(sample))
        assertEquals(objective, copied)
    }

    @Test
    fun `evaluateExact should keep integer sums beyond Long`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(8L))
        val sample = Sample(BooleanArray(0), longArrayOf(1L shl 61))

        assertEquals("18446744073709551616", objective.evaluateExact(sample).toString())
    }

    @Test
    fun `evaluateExact should use exact real values`() {
        val third = BigFraction.ofLong(3L).reciprocal()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val sample = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(1.0 / 3.0), listOf(third))

        assertEquals(third, objective.evaluateExact(sample))
    }

    @Test
    fun `singleIntObjective should be null with a real term`() {
        val objective = LinearObjective(
            intCoefficients = longArrayOf(0L, 3L, 0L),
            realCoefficients = doubleArrayOf(1.0),
        )

        assertNull(objective.singleIntObjective())
    }

    @Test
    fun `singleIntObjective should ignore a zero real coefficient`() {
        val objective = LinearObjective(
            intCoefficients = longArrayOf(0L, 3L, 0L),
            realCoefficients = doubleArrayOf(0.0),
        )

        assertEquals(1, objective.singleIntObjective()?.varId)
    }

    @Test
    fun `evaluate should not wrap beyond Long`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(8L))
        val sample = Sample(BooleanArray(0), longArrayOf(1L shl 61))

        assertEquals(1.8446744073709552e19, objective.evaluate(sample))
    }

    @Test
    fun `evaluate on a live assignment should not wrap beyond Long`() {
        val objective = LinearObjective(boolWeights = longArrayOf(Long.MAX_VALUE, 1L))
        val assignment = Assignment(2, 0).apply {
            setBool(0, true)
            setBool(1, true)
        }

        assertEquals(9223372036854775808.0, objective.evaluate(assignment))
    }

    @Test
    fun `evaluateLong should reject sums exceeding Long`() {
        val objective = LinearObjective(boolWeights = longArrayOf(Long.MAX_VALUE, 1L))
        val sample = Sample(booleanArrayOf(true, true), LongArray(0))

        assertFailsWith<ArithmeticException> { objective.evaluateLong(sample) }
    }

    @Test
    fun `evaluateLong should keep exact sum when overflowing partial terms cancel`() {
        val objective = LinearObjective(boolWeights = longArrayOf(Long.MAX_VALUE, 1L, -2L))
        val sample = Sample(booleanArrayOf(true, true, true), LongArray(0))

        assertEquals(Long.MAX_VALUE - 1L, objective.evaluateLong(sample))
    }

    @Test
    fun `negated should reject Long MIN_VALUE in discrete coefficients or constant`() {
        assertFailsWith<ArithmeticException> {
            LinearObjective(boolWeights = longArrayOf(Long.MIN_VALUE)).negated()
        }
        assertFailsWith<ArithmeticException> {
            LinearObjective(intCoefficients = longArrayOf(Long.MIN_VALUE)).negated()
        }
        assertFailsWith<ArithmeticException> {
            LinearObjective(constant = Long.MIN_VALUE).negated()
        }

        val representable = LinearObjective(
            boolWeights = longArrayOf(Long.MIN_VALUE + 1L),
            intCoefficients = longArrayOf(Long.MIN_VALUE + 1L),
            constant = Long.MIN_VALUE + 1L,
        ).negated()
        assertEquals(Long.MAX_VALUE, representable.boolWeights[0])
        assertEquals(Long.MAX_VALUE, representable.intCoefficients[0])
        assertEquals(Long.MAX_VALUE, representable.constant)
    }

    @Test
    fun `minimizing a negated boolean objective should return the maximum assignment`() {
        val objective = LinearObjective(boolWeights = longArrayOf(Long.MIN_VALUE + 1L))
        val result = BacktrackSolver(boolProblem(1).bake()).minimize(objective.negated())

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertFalse(optimal.sample.boolValue(0))
    }
}
