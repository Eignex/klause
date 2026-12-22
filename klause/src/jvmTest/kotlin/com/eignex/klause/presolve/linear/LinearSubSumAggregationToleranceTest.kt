package com.eignex.klause.presolve.linear

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.FloatSemantics
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.ir.SourceTolerance
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.Presolver
import org.junit.BeforeClass
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals

@RunWith(Parameterized::class)
class LinearSubSumAggregationToleranceTest(
    private val pass: String,
    private val reading: String,
    private val policy: SourceTolerance,
) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0} {1}")
        fun variants(): List<Array<Any>> = listOf("aggregate", "sparsify").flatMap { pass ->
            listOf(
                arrayOf(pass, "absolute", SourceTolerance(SemanticRational.ONE)),
                arrayOf(pass, "relative", SourceTolerance(relative = SemanticRational.ONE)),
            )
        }

        @JvmStatic
        @BeforeClass
        fun initializePresolve() {
            Presolver.runSource(Problem(0, 3, Array(3) { IntDomain(-1, 2) }, rows()),
                PresolveConfig.parse("off,+aggregate"))
        }

        private fun rows() = listOf(
            Linear(intArrayOf(1, -1, -1), intArrayOf(0, 1, 2), LinearOp.EQ, 0),
            Linear(intArrayOf(1, 1), intArrayOf(1, 2), LinearOp.GE, 1),
        )
    }

    @Test
    fun `integer rows should contract when the tolerance covers every row`() {
        val problem = Problem(
            0, 3, Array(3) { IntDomain(-1, 2) }, rows(),
            semantics = SourceSemantics(SourceFormat.MPS, feasibilityTolerance = policy).resolve(),
        )

        assertEquals(listOf(0), contractedColumns(problem), reading)
    }

    @Test
    fun `typed integer rows should contract in a model with real coordinates`() {
        val problem = Problem(
            0, 3, Array(3) { IntDomain(-1, 2) }, rows(),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0),
            semantics = SourceSemantics(
                SourceFormat.IR, floats = FloatSemantics.Continuous, feasibilityTolerance = policy,
            ).resolve(),
        )

        assertEquals(listOf(0), contractedColumns(problem), reading)
    }

    private fun contractedColumns(problem: Problem): List<Int> =
        Presolver.runSource(problem, PresolveConfig.parse("off,+$pass")).problem
            .factors.filterIsInstance<Linear>().single { it.vars.size == 1 }.vars.toList()
}
