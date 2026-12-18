package com.eignex.klause.lp

import com.eignex.klause.RuntimeInitializedTest
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.engine.LpSolveContext
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class OpenIntBoundsTest : RuntimeInitializedTest() {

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
        // n = r1 + r2, r1 = r2, r1 + r2 <= 7: every row has two open real terms, so only the LP bounds n.
        val rows = listOf(
            realRow(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0, -1.0), LinearOp.EQ, 0.0),
            realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0),
            realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0), LinearOp.LE, 7.0),
        )
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null)), emptyList(), realConstraints = rows)
        assertEquals(7L, out.bounds[0].hi)
    }

    @Test
    fun `obbt should descale a decimal real bound to the exact integer floor`() {
        // r1 + r2 <= 6.6 rationalizes at scale 10 and divides back out to floor(6.6) = 6.
        val rows = listOf(
            realRow(longArrayOf(1), intArrayOf(0), doubleArrayOf(-1.0, -1.0), LinearOp.EQ, 0.0),
            realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, -1.0), LinearOp.EQ, 0.0),
            realRow(longArrayOf(), intArrayOf(), doubleArrayOf(1.0, 1.0), LinearOp.LE, 6.6),
        )
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null)), emptyList(), realConstraints = rows)
        assertEquals(6L, out.bounds[0].hi)
    }

    @Test
    fun `obbt should propagate a closed side into a later variable bound`() {
        // y = x, x <= 4; both open above.
        val rows = listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 4),
            Linear(intArrayOf(1, -1), intArrayOf(1, 0), LinearOp.EQ, 0),
        )
        val out = tightenOpenIntBounds(arrayOf(OpenIntBounds(0L, null), OpenIntBounds(0L, null)), rows)
        assertEquals(4L, out.bounds[0].hi)
        assertEquals(4L, out.bounds[1].hi)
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
