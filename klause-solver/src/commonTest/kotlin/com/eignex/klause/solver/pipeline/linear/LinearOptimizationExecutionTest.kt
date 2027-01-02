package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.factor.arithmetic.ExactSearchRow
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Term
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.realProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.theory.OpenTheoryRequest
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class LinearOptimizationExecutionTest {
    private val third = BigFraction.of(BIG_ONE, parseBigInt("3"))

    @Test
    fun `direct exact backtrack execution should complete across a small source lp work quantum`() {
        val x = intArrayOf(Term.ofRealVar(0))
        val three = listOf(BigFraction.ofLong(3))
        val model = realProblem(
            ExactSearchRow.of(x, three, LinearOp.GE, BigFraction.ONE),
            ExactSearchRow.of(x, three, LinearOp.LE, BigFraction.ofLong(2)),
        )
        val request = OpenTheoryRequest(model, LinearObjective(realCoefficients = doubleArrayOf(1.0)))
        val tuning = EngineTuning(lp = LpTuning.DEFAULT.copy(sourceLpWorkQuantum = 1L))

        val execution = OpenTheoryPipeline.execute(
            request,
            TheoryParams(),
            engine = FiniteEngine.BACKTRACK,
            cores = 1,
            tuning = tuning,
        )

        val optimum = assertIs<OpenTheoryOptimum.Optimal>(assertIs<OpenTheoryExecution.Optimize>(execution).result)
        assertEquals(third, optimum.value)
    }
}
