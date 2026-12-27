package com.eignex.klause.bnb.linear

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class NumericalLinearFbbtTest {
    private fun side(v: Long) = ExactLpSide(ExactLpNumber.of(v))

    private fun row(rhs: BigFraction, vararg terms: Pair<Int, BigFraction>) = ExactRationalInequality(
        columns = IntArray(terms.size) { terms[it].first },
        coefficients = terms.map { it.second },
        rhs = rhs,
    )

    @Test
    fun `propagateLinearFbbt tightens integer bounds across coupled mixed rows`() {
        // Real y in [0, 10], int x in [0, 10]:
        // Row 0: -y <= -6  => y >= 6
        // Row 1: 2*x + y <= 11 => 2*x <= 5 => x <= 2
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(0L), side(10L)), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(10L)), integral = true),
        )
        val rows = listOf(
            row(BigFraction.ofLong(-6L), 0 to BigFraction.MINUS_ONE),
            row(BigFraction.ofLong(11L), 1 to BigFraction.ofLong(2L), 0 to BigFraction.ONE),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ofLong(10L)),
            feasibilityTolerance = 1e-6,
            maxPasses = 4,
            maxWork = 1024L,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(1, tightened.tightenedCount)
        assertEquals(BigFraction.ofLong(2L), tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt detects infeasible integer box`() {
        // x in [0, 1] integer, 2*x <= 1 and -2*x <= -1 => x <= 0 and x >= 1 => infeasible.
        val columns = listOf(ExactLpColumn(ExactLpBounds(side(0L), side(1L)), integral = true))
        val rows = listOf(
            row(BigFraction.ONE, 0 to BigFraction.ofLong(2L)),
            row(BigFraction.MINUS_ONE, 0 to BigFraction.ofLong(-2L)),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 0,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ONE),
            feasibilityTolerance = 1e-6,
            maxPasses = 4,
            maxWork = 1024L,
            stop = ExecutionControl.Never,
        )

        assertIs<NumericalFbbtResult.Infeasible>(result)
    }

    @Test
    fun `propagateLinearFbbt preserves tolerance feasible points near row boundary`() {
        // x in [0, 1] integer, x <= 1 - 1e-8. With tol = 1e-6, x = 1 is tolerance-feasible and must not be pruned!
        val columns = listOf(ExactLpColumn(ExactLpBounds(side(0L), side(1L)), integral = true))
        val almostOne = BigFraction.ofLong(99_999_999L) / BigFraction.ofLong(100_000_000L)
        val rows = listOf(row(almostOne, 0 to BigFraction.ONE))

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 0,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ONE),
            intUpper = arrayOf(BigFraction.ONE),
            feasibilityTolerance = 1e-6,
            maxPasses = 4,
            maxWork = 1024L,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(BigFraction.ONE, tightened.intUpper[0])
    }
}
