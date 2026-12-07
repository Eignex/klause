package com.eignex.klause.ir

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.RealAbs
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNull

class ToleranceRowScaleTest {
    private fun source(vararg coefficients: Long) = LinearSourceProblem(
        listOf(LinearSourceVariable("x", false)),
        coefficients.map { LinearSourceRow(listOf(LinearSourceTerm(0, SemanticRational.ofLong(it)))) },
    )

    private fun LinearSourceProblem.exponents(): List<Int> {
        val scale = checkNotNull(toleranceRowScale(ExecutionControl.Never))
        return rowValues.indices.map { scale.exponent(it) }
    }

    @Test
    fun `a row of large coefficients should take the power of two that rounds its largest magnitude to one`() {
        assertEquals(listOf(-35), source(30_000_000_000L).exponents())
    }

    @Test
    fun `a matrix inside the no scaling window should keep every row in source units`() {
        assertEquals(listOf(0, 0), source(1L, 4L).exponents())
    }

    @Test
    fun `a factor model should group row exponents by factor`() {
        val large = Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(3e10), LinearOp.GE, 1e10)
        val problem = Problem.of(0, 0, arrayOf<IntDomain>(), arrayOf(RealAbs(0, 1), large), numRealVars = 2,
            realLower = doubleArrayOf(0.0, 0.0), realUpper = doubleArrayOf(1.0, 1.0))

        val scale = checkNotNull(problem.toleranceRowScale(ExecutionControl.Never))

        assertEquals(listOf(0, -35), problem.factors.indices.map { scale.exponent(it) })
    }

    @Test
    fun `a scale build should stop once its budget is spent`() {
        var work = 0L
        val control = ExecutionControl(Cancellation { work > 0L }, WorkMeter { work += it })

        assertNull(source(30_000_000_000L).toleranceRowScale(control))
    }
}
