package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.realProblem
import com.eignex.klause.realRow
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class OpenPortfolioLimitTest {
    @Test
    fun `strict bounds should end at a proved limit beside an interior point`() {
        val model = realProblem(
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 0.0, strict = true),
            realRow(intArrayOf(0), doubleArrayOf(1.0), LinearOp.LE, 1.0, strict = true),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))

        for (maximize in listOf(false, true)) {
            for (cores in listOf(1, 2)) {
                val request = OpenTheoryRequest(model, objective, maximize)
                val params = TheoryParams(openWorkLimit = 1000, maxFlips = 0)
                val result = request.optimize(params, FiniteEngine.MIXED, cores)

                val bounded = assertIs<OpenTheoryOptimum.Bounded>(result.result)
                assertEquals(if (maximize) BigFraction.MINUS_ONE else BigFraction.ZERO, result.evidence.limitBound)
                val point = assertIs<SourceValue.Rational>(assertNotNull(result.acceptedIncumbent).value).value
                assertTrue(point > BigFraction.ZERO && point < BigFraction.ONE)
                assertEquals(if (maximize) point.negated() else point, bounded.value)
            }
        }
    }
}
