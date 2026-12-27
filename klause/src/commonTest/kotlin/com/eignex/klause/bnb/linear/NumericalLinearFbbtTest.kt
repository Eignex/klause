package com.eignex.klause.bnb.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull

class NumericalLinearFbbtTest {
    private fun side(v: Long) = ExactLpSide(ExactLpNumber.of(v))

    private fun frac(num: Long, den: Long) = BigFraction.of(bigIntOf(num), bigIntOf(den))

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
            row(BigFraction.ofLong(11L), 0 to BigFraction.ONE, 1 to BigFraction.ofLong(2L)),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ofLong(10L)),
            absTolerance = 1e-6,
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
            absTolerance = 1e-6,
            stop = ExecutionControl.Never,
        )

        assertIs<NumericalFbbtResult.Infeasible>(result)
    }

    @Test
    fun `propagateLinearFbbt preserves tolerance feasible points near row boundary`() {
        // x in [0, 1] integer, x <= 1 - 1e-8. With tol = 1e-6, x = 1 is tolerance-feasible and must not be pruned.
        val columns = listOf(ExactLpColumn(ExactLpBounds(side(0L), side(1L)), integral = true))
        val almostOne = frac(99_999_999L, 100_000_000L)
        val rows = listOf(row(almostOne, 0 to BigFraction.ONE))

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 0,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ONE),
            intUpper = arrayOf(BigFraction.ONE),
            absTolerance = 1e-6,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(BigFraction.ONE, tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt honors equilibrated source row scaling on poorly scaled rows`() {
        // 2^30 * y + x <= -0.5, y >= 0 real, x in [0, 1] integer, tol = 1e-6:
        // Equilibrated row exponent is -30 so x = y = 0 is tolerance-feasible and must not be refuted.
        val scale = BigFraction.ofLong(1L shl 30)
        val half = frac(-1L, 2L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0, 1)),
            factors = listOf(
                Linear.exact(
                    intArrayOf(Term.ofRealVar(0), Term.ofIntVar(0)),
                    listOf(scale, BigFraction.ONE),
                    LinearOp.LE,
                    half,
                ),
            ),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        )
        val rowScale = assertNotNull(problem.toleranceRowScale(ExecutionControl.Never))
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(0L), null), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(1L)), integral = true),
        )
        val rows = listOf(row(half, 0 to scale, 1 to BigFraction.ONE))

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ONE),
            absTolerance = 1e-6,
            rowExponents = intArrayOf(rowScale.exponent(0, 0)),
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(BigFraction.ZERO, tightened.intLower[0])
        assertEquals(BigFraction.ONE, tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt expands real declaration bounds by source feasibility slack`() {
        // y >= 0 real, x = 0 integer, y + x <= -1.5e-6 with absTolerance = 1e-6:
        // y = -0.75e-6 satisfies both declaration slack (y >= -1e-6) and row slack (y <= -0.5e-6).
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(0L), null), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(0L)), integral = true),
        )
        val rhs = frac(-3L, 2_000_000L)
        val rows = listOf(row(rhs, 0 to BigFraction.ONE, 1 to BigFraction.ONE))

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ZERO),
            absTolerance = 1e-6,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(BigFraction.ZERO, tightened.intLower[0])
        assertEquals(BigFraction.ZERO, tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt skips propagation under positive relative tolerance`() {
        // Coalesced rows (e.g. 100*y - 99*y + x <= 0 -> y + x <= 0) and Boolean-folded rows lose
        // authored term magnitudes; under positive relative tolerance FBBT must not refute feasible points.
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(1L), side(1L)), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(0L)), integral = true),
        )
        val rows = listOf(row(BigFraction.ZERO, 0 to BigFraction.ONE, 1 to BigFraction.ONE))

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ZERO),
            absTolerance = 1e-6,
            relTolerance = 0.02,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(0, tightened.tightenedCount)
        assertEquals(BigFraction.ZERO, tightened.intLower[0])
        assertEquals(BigFraction.ZERO, tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt installs finite real bounds from open endpoints and cascades to integers`() {
        // Real y >= 0 (hi = +Infinity), int x in [0, 10]; rows y <= 2 and x - y <= 0 => x <= 2.
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(0L), null), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(10L)), integral = true),
        )
        val rows = listOf(
            row(BigFraction.ofLong(2L), 0 to BigFraction.ONE),
            row(BigFraction.ZERO, 0 to BigFraction.MINUS_ONE, 1 to BigFraction.ONE),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ofLong(10L)),
            absTolerance = 1e-6,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(1, tightened.tightenedCount)
        assertEquals(BigFraction.ofLong(2L), tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt retains small finite real bound tightenings and propagates to integers`() {
        // Real y in [0, 10], int x in [0, 10]; rows y <= 9 and x - y <= 0 => x <= 9.
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(side(0L), side(10L)), integral = false),
            ExactLpColumn(ExactLpBounds(side(0L), side(10L)), integral = true),
        )
        val rows = listOf(
            row(BigFraction.ofLong(9L), 0 to BigFraction.ONE),
            row(BigFraction.ZERO, 0 to BigFraction.MINUS_ONE, 1 to BigFraction.ONE),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 1,
            numIntVars = 1,
            columns = columns,
            intLower = arrayOf(BigFraction.ZERO),
            intUpper = arrayOf(BigFraction.ofLong(10L)),
            absTolerance = 1e-6,
            stop = ExecutionControl.Never,
        )

        val tightened = assertIs<NumericalFbbtResult.Tightened>(result)
        assertEquals(1, tightened.tightenedCount)
        assertEquals(BigFraction.ofLong(9L), tightened.intUpper[0])
    }

    @Test
    fun `propagateLinearFbbt terminates within pass cap on open continuous difference cycles`() {
        // Real y0, y1 <= 0 (open below): y0 - y1 <= -1 and y1 - y0 <= 0 form an infeasible cycle that
        // drifts monotonically toward -Infinity; pass cap hands residual cleanly to the node LP.
        val columns = listOf(
            ExactLpColumn(ExactLpBounds(null, side(0L)), integral = false),
            ExactLpColumn(ExactLpBounds(null, side(0L)), integral = false),
        )
        val rows = listOf(
            row(BigFraction.MINUS_ONE, 0 to BigFraction.ONE, 1 to BigFraction.MINUS_ONE),
            row(BigFraction.ZERO, 0 to BigFraction.MINUS_ONE, 1 to BigFraction.ONE),
        )

        val result = propagateLinearFbbt(
            rows = rows,
            numRealVars = 2,
            numIntVars = 0,
            columns = columns,
            intLower = emptyArray(),
            intUpper = emptyArray(),
            absTolerance = 1e-6,
            maxPasses = 8,
            stop = ExecutionControl.Never,
        )

        assertIs<NumericalFbbtResult.Tightened>(result)
    }
}
