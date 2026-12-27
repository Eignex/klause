package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.Factor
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

    private fun runningSumProblem(count: Int, extraFactors: List<Factor> = emptyList()): Problem {
        val factors = ArrayList<Factor>(count + extraFactors.size)
        factors.add(
            Linear(
                intVars = intArrayOf(0),
                intCoeffs = doubleArrayOf(-1.0),
                realVars = intArrayOf(0),
                realCoeffs = doubleArrayOf(1.0),
                op = LinearOp.EQ,
                bound = 0.0,
            ),
        )
        for (i in 1 until count) {
            factors.add(
                Linear(
                    intVars = intArrayOf(i),
                    intCoeffs = doubleArrayOf(-1.0),
                    realVars = intArrayOf(i, i - 1),
                    realCoeffs = doubleArrayOf(1.0, -1.0),
                    op = LinearOp.EQ,
                    bound = 0.0,
                ),
            )
        }
        factors.addAll(extraFactors)
        return Problem(
            numBoolVars = 0,
            numIntVars = count,
            intDomains = Array(count) { IntDomain(0, 1) },
            factors = factors,
            numRealVars = count,
            realLower = DoubleArray(count) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(count) { Double.POSITIVE_INFINITY },
        )
    }

    @Test
    fun `running sum definitions without consumers should finish within a linear work budget`() {
        val count = 2_000
        val problem = runningSumProblem(count)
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
        val terminal = Linear(
            intVars = IntArray(0),
            intCoeffs = DoubleArray(0),
            realVars = intArrayOf(count - 1),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.LE,
            bound = 5.0,
        )
        val problem = runningSumProblem(count, listOf(terminal))
        var work = 0L
        val control = ExecutionControl(Cancellation { work >= 500_000L }, WorkMeter { work += it })

        val projected = assertNotNull(problem.withIntegerRealImages(control))

        val projectedIntRows = projected.factors.filterIsInstance<Linear>().filter { it.realVars.isEmpty() }
        assertEquals(1, projectedIntRows.size)
        assertEquals(count, projectedIntRows.single().vars.size)
        assertEquals(LinearOp.LE, projectedIntRows.single().op)
    }
}
