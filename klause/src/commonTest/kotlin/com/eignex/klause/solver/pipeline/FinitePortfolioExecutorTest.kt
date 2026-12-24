package com.eignex.klause.solver.pipeline

import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.portfolio.ArmFamily
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioBuilder
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.exactlyOneOver
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.booleanIncumbentShares
import com.eignex.klause.solver.pipeline.finite.portfolioExecutor
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue

class FinitePortfolioExecutorTest {
    @Test
    fun `diagnostic finite invocations should reproduce the source schedule and rewards`() {
        val traces = List(2) {
            val source = exactlyOneOver(8)
            val objective = LinearObjective(LongArray(8) { (8 - it).toLong() })
            val prepared = source.prepareExecutionPlan(objective, preferFinite = true)
            val scenario = PortfolioScenario(cores = 1, arms = 6, kind = Kind.COP, engine = EngineMix.MIXED,
                seed = 17, sliceWork = 1, maxSliceWork = 4, diagnosticWorkLimit = 256)
            val trace = mutableListOf<PortfolioEvent>()
            val executor = FinitePipeline.portfolioExecutor(source.bake(), scenario, objective,
                { _, event -> if (event is SearchEvent.PortfolioDiagnostic) trace += event.event },
                null, prepared, ExecutionControl.Never)

            executor.use { it.minimize(ExecutionControl.Never, null) }
            trace
        }

        assertEquals(traces[0], traces[1])
        assertTrue(traces[0].filterIsInstance<PortfolioEvent.Selected>().map { it.arm }.distinct().size > 1)
        assertTrue(traces[0].any { it is PortfolioEvent.Rewarded })
        assertTrue(traces[0].any { it is PortfolioEvent.Imported })
        assertIs<PortfolioEvent.Finished>(traces[0].last())
    }

    @Test
    fun `bounded Boolean proof service should preserve one feasibility share for complete siblings`() {
        val problem = Problem(2, 0, emptyArray(), emptyArray()).bake()
        val objective = LinearObjective(longArrayOf(1, 2))
        for ((cores, arms) in listOf(
            1 to PortfolioScenario.DEFAULT_ARMS,
            1 to 12,
            2 to PortfolioScenario.DEFAULT_ARMS,
        )) {
            val workers = PortfolioBuilder.build(
                problem,
                PortfolioScenario.sequential(Kind.COP).copy(cores = cores, arms = arms),
                objective,
            )

            try {
                val shares = booleanIncumbentShares(workers)

                if (cores == 1) {
                    val families = workers.map { it.family }.distinct().size
                    assertEquals(1.0 / families, shares.sum())
                    for ((index, worker) in workers.withIndex()) {
                        assertEquals(
                            worker.family == ArmFamily.Backtrack && !worker.auxiliaryProof && !worker.improvementOnly,
                            shares[index] > 0.0,
                        )
                    }
                    if (arms == 12) {
                        assertTrue(
                            workers.any {
                                it.family == ArmFamily.Backtrack && !it.auxiliaryProof && it.improvementOnly
                            },
                        )
                    }
                } else {
                    assertTrue(shares.isEmpty())
                }
            } finally {
                workers.forEach { it.close() }
            }
        }
    }

    @Test
    fun `conditional root floors should not prove the unconditioned source optimum`() {
        val source = Problem(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val prepared = source.prepareExecutionPlan(objective, preferFinite = true)
        val scenario = PortfolioScenario(
            cores = 1,
            arms = 1,
            kind = Kind.COP,
            engine = EngineMix.BACKTRACK,
            btEdit = { it.copy(assumptions = Assumptions.None.withInt(0, 1L)) },
        )
        val invocation = FinitePipeline.portfolioExecutor(
            source.bake(), scenario, objective, null,
            null, prepared, ExecutionControl.Never,
        )

        val result = invocation.use { it.minimize(ExecutionControl.Never, null) }

        assertFalse(result is MinimizeResult.Optimal)
    }

    @Test
    fun `finite source factories should keep their selected plan through shared construction`() {
        val source = Problem(0, 1, arrayOf(IntDomain(1, 2)), emptyArray())
        val prepared = source.prepareExecutionPlan(preferFinite = true)
        val problem = source.bake()
        val scenario = PortfolioScenario(cores = 1, arms = 1, kind = Kind.CSP, engine = EngineMix.BACKTRACK, seed = 17)
        val invocation = assertIs<PortfolioInvocation>(
            FinitePipeline.portfolioExecutor(
                problem, scenario, null, null, null, prepared, ExecutionControl.Never,
            ),
        )

        val result = invocation.use { it.solve(ExecutionControl.Never) }

        val witness = assertIs<SolveResult.Sat>(result).assignment
        assertSame(prepared, invocation.preparedPlan)
        assertTrue(witness.intValue(0) in 1L..2L)
    }
}
