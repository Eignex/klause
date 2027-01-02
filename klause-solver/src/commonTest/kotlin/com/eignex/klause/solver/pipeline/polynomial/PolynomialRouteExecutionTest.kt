package com.eignex.klause.solver.pipeline.polynomial

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.arithmetic.Product
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.optimizeSource
import com.eignex.klause.solver.pipeline.solveSource
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class PolynomialRouteExecutionTest {
    @Test
    fun `exact polynomial satisfaction should satisfy symmetric Boolean assumptions`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Product.real(0, 0, 1),
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.EQ, 2.0),
            ),
            numRealVars = 2,
            realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
        )
        val assumptions = Assumptions(bools = mapOf(0 to true, 1 to false))

        val result = problem.solveSource(
            BacktrackParams(randomSeed = 0L, assumptions = assumptions),
        )

        val sat = assertIs<OpenTheoryResult.Sat>(result)
        assertTrue(sat.assignment.boolValue(0))
        assertFalse(sat.assignment.boolValue(1))
    }

    @Test
    fun `exact polynomial minimization should find the optimum under symmetric Boolean assumptions`() {
        val problem = Problem(
            numBoolVars = 2,
            numIntVars = 1,
            intDomains = arrayOf(IntDomain(0L, 3L)),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Product.real(0, 0, 1),
                Linear(intArrayOf(), doubleArrayOf(), intArrayOf(1), doubleArrayOf(1.0), LinearOp.EQ, 2.0),
            ),
            numRealVars = 2,
            realLower = DoubleArray(2) { Double.NEGATIVE_INFINITY },
            realUpper = DoubleArray(2) { Double.POSITIVE_INFINITY },
        )
        val assumptions = Assumptions(bools = mapOf(0 to true, 1 to false))
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))

        val result = problem.optimizeSource(
            objective,
            BacktrackParams(randomSeed = 0L, assumptions = assumptions),
        ).answer

        val optimum = assertIs<SourceAnswer.Optimal>(result)
        val score = when (val value = optimum.value) {
            is SourceValue.Rational -> value.value
            is SourceValue.Algebraic -> assertIs<BigFraction>(value.value.rational)
            else -> error("unexpected objective value: $value")
        }
        assertEquals(BigFraction.ZERO, score)
        assertTrue(optimum.point.boolValue(0))
        assertFalse(optimum.point.boolValue(1))
        assertEquals("0", optimum.point.intValue(0))
    }
}
