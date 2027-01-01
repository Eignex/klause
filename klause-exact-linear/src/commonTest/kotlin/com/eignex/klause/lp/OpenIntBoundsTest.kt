package com.eignex.klause.lp

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class OpenIntBoundsTest {
    @Test
    fun `an overflowing deduction should not hide earlier progress from dependent rows`() {
        val high = Long.MAX_VALUE - 2
        val bounds = arrayOf(OpenIntBounds(-2, high), OpenIntBounds(2, 10), OpenIntBounds(-2, high))
        val rows = listOf(
            Linear(longArrayOf(-1, 1), intArrayOf(0, 2), LinearOp.LE, 0L),
            Linear(longArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, Long.MAX_VALUE - 1),
        )

        val result = tightenOpenIntBounds(bounds, rows)

        assertEquals(high - 1, result.bounds[2].hi)
    }

    @Test
    fun `numerical probing should leave a side open when a rounded coefficient hides its ray`() {
        val large = 1L shl 54
        val rows = listOf(
            Linear(longArrayOf(1L, large, large + 1L), intArrayOf(0, 1, 2), LinearOp.EQ, 0L),
            Linear(longArrayOf(large, large), intArrayOf(1, 2), LinearOp.EQ, 0L),
        )

        val out = tightenOpenIntBounds(Array(3) { OpenIntBounds(null, null) }, rows,
            context = LpSolveContext.finite(numerical = true))

        assertEquals(null to null, out.bounds[0].lo to out.bounds[0].hi)
    }

    @Test
    fun `obbt should leave a side open when no constraint bounds it`() {
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null)), emptyList())
        assertNull(out.bounds[0].hi)
    }

    @Test
    fun `obbt should close an upper side through free reals to the exact bound`() {
        for ((limit, bound) in listOf(7.0 to 7L, 6.6 to 6L)) {
            // n = r1 + r2, r1 = r2, r1 + r2 <= limit: every row has two open real terms, so only the LP bounds n.
            // A limit of 6.6 rationalizes at scale 10 and divides back out to floor(6.6) = 6.
            val rows = listOf(
                realRow(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0, -1.0), LinearOp.EQ, 0.0),
                realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0),
                realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0), LinearOp.LE, limit),
            )
            val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null)), emptyList(), realConstraints = rows)
            assertEquals(bound, out.bounds[0].hi)
        }
    }

    @Test
    fun `obbt should refute rows that cross a variable bounds`() {
        // x <= 3 and x >= 5.
        val rows = listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 3),
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.GE, 5),
        )
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null)), rows)
        assertTrue(out.refuted)
    }

    @Test
    fun `open relaxation should create one unsplit column per free or open below variable`() {
        val bounds = arrayOf(
            OpenIntBounds(null, null),
            OpenIntBounds(null, -4L),
            OpenIntBounds(2L, null),
        )
        val intRows = listOf(Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.GE, -10L))
        val realRows = listOf(
            realRow(longArrayOf(1L), intArrayOf(2), doubleArrayOf(1.0, -2.0), LinearOp.LE, 5.0),
        )
        val rx = openRelaxation(
            bounds = bounds,
            constraints = intRows,
            realConstraints = realRows,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, Double.NEGATIVE_INFINITY),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, -3.0),
        )

        assertEquals(5, rx.builder.varCount)
        assertEquals(2, rx.builder.rowCount)
        assertEquals(3, rx.col.size)
        assertEquals(2, rx.realCol.size)
        val model = rx.builder.build(com.eignex.klause.lp.engine.Sense.MINIMIZE)
        assertEquals(false, model.hasFiniteLower(rx.col[0]))
        assertEquals(false, model.hasFiniteUpper(rx.col[0]))
        assertEquals(false, model.hasFiniteLower(rx.col[1]))
        assertEquals(-4.0, model.upperD(rx.col[1]))
        assertEquals(2.0, model.lowerD(rx.col[2]))
        assertEquals(false, model.hasFiniteUpper(rx.col[2]))
        assertEquals(false, model.hasFiniteLower(rx.realCol.getValue(1)))
        assertEquals(-3.0, model.upperD(rx.realCol.getValue(1)))
    }

    @Test
    fun `obbt should close both sides of free variables without splitting columns`() {
        // x + y <= 3, x - y <= 5, -x + y <= 1, -x - y <= 7 => x in [-4, 4], y in [-6, 2]
        val rows = listOf(
            Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 3L),
            Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.LE, 5L),
            Linear(longArrayOf(-1L, 1L), intArrayOf(0, 1), LinearOp.LE, 1L),
            Linear(longArrayOf(-1L, -1L), intArrayOf(0, 1), LinearOp.LE, 7L),
        )
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(null, null), OpenIntBounds(null, null)), rows)

        assertEquals(-4L, out.bounds[0].lo)
        assertEquals(4L, out.bounds[0].hi)
        assertEquals(-6L, out.bounds[1].lo)
        assertEquals(2L, out.bounds[1].hi)
    }

    @Test
    fun `numerical fbbt should widen integer and mixed bounds by source feasibility tolerance`() {
        val half = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(2L)))
        val intOut = tightenOpenIntBounds(
            arrayOf(OpenIntBounds(0L, null)),
            listOf(Linear(longArrayOf(2L), intArrayOf(0), LinearOp.LE, 1L)),
            context = LpSolveContext.finite(numerical = true),
            sourceTolerance = half,
        )
        assertFalse(intOut.refuted)
        assertTrue(intOut.bounds[0].hi == null || intOut.bounds[0].hi!! >= 1L)

        val defaultTol = SourceTolerance(SemanticRational.of(bigIntOf(1L), bigIntOf(10_000_000L)))
        val mixedRow = Linear(
            intArrayOf(0),
            doubleArrayOf(10_000_000.0),
            intArrayOf(0),
            doubleArrayOf(1.0),
            LinearOp.LE,
            9_999_999.0,
        )
        val mixedOut = tightenOpenIntBounds(
            arrayOf(OpenIntBounds(0L, null)),
            emptyList(),
            realConstraints = listOf(mixedRow),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(1.0),
            context = LpSolveContext.finite(numerical = true),
            sourceTolerance = defaultTol,
        )
        assertFalse(mixedOut.refuted)
        assertTrue(mixedOut.bounds[0].hi == null || mixedOut.bounds[0].hi!! >= 1L)
    }

    @Test
    fun `numerical fbbt should leave sides open under positive relative tolerance with open neighbors`() {
        val relative = SourceTolerance(relative = SemanticRational.of(bigIntOf(1L), bigIntOf(1000L)))
        val rows = listOf(Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.LE, 1L))
        val out = tightenOpenIntBounds(
            arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null)),
            rows,
            context = LpSolveContext.finite(numerical = true),
            sourceTolerance = relative,
        )

        assertFalse(out.refuted)
        assertNull(out.bounds[0].hi)
        assertNull(out.bounds[1].hi)
    }

    @Test
    fun `numerical fbbt should preserve relative-activity slack when one column dominates the row sum`() {
        val half = SourceTolerance(relative = SemanticRational.of(bigIntOf(1L), bigIntOf(2L)))
        val rows = listOf(Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.LE, 0L))
        val out = tightenOpenIntBounds(
            arrayOf(OpenIntBounds(0L, 10_000_000_000_000_000L), OpenIntBounds(0L, 1L)),
            rows,
            context = LpSolveContext.finite(numerical = true),
            sourceTolerance = half,
        )

        assertFalse(out.refuted)
        assertTrue(out.bounds[0].hi == null || out.bounds[0].hi!! >= 3L)
    }

    @Test
    fun `neighborhood probes should close open integer bounds when seed rows follow coupled rows`() {
        // Every variable starts free so FBBT leaves all sides open; seeding v0 visits row 2 before rows 0 and 1,
        // exercising reverse-order BFS discovery when row count exceeds obbtMaxLpRows.
        val rows = listOf(
            Linear(longArrayOf(1L, 1L), intArrayOf(1, 2), LinearOp.LE, 5L),
            Linear(longArrayOf(1L, -1L), intArrayOf(1, 2), LinearOp.LE, 5L),
            Linear(longArrayOf(1L, -1L), intArrayOf(0, 1), LinearOp.LE, 0L),
        )
        val bounds = Array(3) { OpenIntBounds(null, null) }
        val out = tightenOpenIntBounds(
            bounds,
            rows,
            tuning = LpTuning(obbtMaxLpRows = 2, obbtNeighborhoodRows = 16),
        )

        assertFalse(out.refuted)
        assertEquals(5L, out.bounds[0].hi)
    }

    private fun realRow(
        intCoeffs: LongArray,
        intVars: IntArray,
        realCoeffs: DoubleArray,
        op: LinearOp,
        bound: Double,
    ): Linear = Linear(
        intVars,
        DoubleArray(intCoeffs.size) { intCoeffs[it].toDouble() },
        intArrayOf(0, 1),
        realCoeffs,
        op,
        bound,
    )
}
