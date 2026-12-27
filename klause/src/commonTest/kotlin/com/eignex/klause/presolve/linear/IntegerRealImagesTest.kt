package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntBounds
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class IntegerRealImagesTest {

    @Test
    fun `running sum definitions without consumers should finish within a linear work budget`() {
        val count = 2_000
        val factors = Array<Factor>(count) { i ->
            if (i == 0) {
                Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0)
            } else {
                Linear(
                    intArrayOf(i),
                    doubleArrayOf(-1.0),
                    intArrayOf(i, i - 1),
                    doubleArrayOf(1.0, -1.0),
                    LinearOp.EQ,
                    0.0,
                )
            }
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = count,
            realLower = DoubleArray(count) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(count) { Double.POSITIVE_INFINITY },
        )
        var work = 0L
        var stopped = false
        val control = ExecutionControl(
            Cancellation {
                if (work >= 500_000L) {
                    stopped = true
                    true
                } else {
                    false
                }
            },
            WorkMeter { work += it },
        )

        val projected = problem.withIntegerRealImages(control)

        assertNull(projected)
        assertFalse(stopped)
    }

    @Test
    fun `running sum definitions with a terminal inequality should project in linear work`() {
        val count = 2_000
        val factors = Array<Factor>(count + 1) { i ->
            when (i) {
                0 -> Linear(intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), doubleArrayOf(1.0), LinearOp.EQ, 0.0)
                count -> Linear(
                    IntArray(0),
                    DoubleArray(0),
                    intArrayOf(count - 1),
                    doubleArrayOf(1.0),
                    LinearOp.LE,
                    5.0,
                )
                else -> Linear(
                    intArrayOf(i),
                    doubleArrayOf(-1.0),
                    intArrayOf(i, i - 1),
                    doubleArrayOf(1.0, -1.0),
                    LinearOp.EQ,
                    0.0,
                )
            }
        }
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = count,
            realLower = DoubleArray(count) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(count) { Double.POSITIVE_INFINITY },
        )
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 500_000L }, WorkMeter { work += it })

        val projected = assertNotNull(problem.withIntegerRealImages(control))

        val projectedIntRows = projected.factors.filterIsInstance<Linear>().filter { it.realVars.isEmpty() }
        assertEquals(1, projectedIntRows.size)
        assertEquals(count, projectedIntRows.single().vars.size)
        assertEquals(LinearOp.LE, projectedIntRows.single().op)
    }

    @Test
    fun `adding an integer product image should preserve narrower source model bounds`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0L, 2L)),
            factors = listOf(
                Linear(
                    intVars = intArrayOf(0),
                    intCoeffs = doubleArrayOf(-1.0),
                    realVars = intArrayOf(0),
                    realCoeffs = doubleArrayOf(1.0),
                    op = LinearOp.EQ,
                    bound = 0.0,
                ),
                Product.real(0, 0, 1),
            ),
            numRealVars = 2,
            realLower = doubleArrayOf(Double.NEGATIVE_INFINITY, 0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY, 0.0),
            modelBounds = IntBounds.fromModelBounds(longArrayOf(1L), longArrayOf(2L), openLo = null, openHi = null),
        )

        val projected = assertNotNull(problem.withIntegerRealImages(ExecutionControl.Never))

        assertEquals(2, projected.numIntVars)
        assertEquals(1L, projected.intBounds.lower(0))
        assertEquals(2L, projected.intBounds.upper(0))
        assertEquals(IntDomain(1L, 2L), projected.finiteIntDomain(0))
        assertEquals(IntDomain(1L, 4L), projected.finiteIntDomain(1))
    }
}
