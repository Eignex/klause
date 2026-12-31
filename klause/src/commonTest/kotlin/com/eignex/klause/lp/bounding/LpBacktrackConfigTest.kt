package com.eignex.klause.lp.bounding

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.count.SampleQuality
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.cut.CutExchange
import com.eignex.klause.lp.cut.CutSharing
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.SolveResult
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertTrue

class LpBacktrackConfigTest {
    @Test
    fun `real problem should solve when LP relaxation is configured on params`() {
        val problem = realProblem(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val params = BacktrackParams(randomSeed = 0L).withLp(lpConfig = LpConfig.AUTO)

        val result = assertIs<SolveResult.Sat>(BacktrackSolver(problem.bake()).solve(params))

        assertTrue(result.assignment.reals[0] >= 1.0)
    }

    @Test
    fun `stripping external state should drop cut exchange while keeping LP plan`() {
        val exchange = object : CutExchange {
            override fun exchange(sharing: CutSharing) = Unit
        }
        val config = LpBacktrackConfig(lpPlan = LpPlan(bounding = true), cutExchange = exchange)

        val stripped = assertIs<LpBacktrackConfig>(config.withoutExternalState())

        assertTrue(config.exchangesExternalState)
        assertFalse(stripped.exchangesExternalState)
        assertTrue(stripped.lpPlan.bounding)
    }

    @Test
    fun `open accurate session sampling should use LP relaxation configured on params`() {
        val problem = realProblem(
            Linear(intArrayOf(), doubleArrayOf(), intArrayOf(0), doubleArrayOf(1.0), LinearOp.GE, 1.0),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(2.0),
        )
        val config = SamplingConfig(quality = SampleQuality.ACCURATE, seed = 0L)
        val params = BacktrackParams(randomSeed = 0L).withLp(lpConfig = LpConfig.AUTO)

        val sample = BacktrackSolver(problem.bake()).session().use { session ->
            session.openSamples(config, params).use { it.next() }
        }

        assertTrue(sample.reals[0] >= 1.0)
    }
}
