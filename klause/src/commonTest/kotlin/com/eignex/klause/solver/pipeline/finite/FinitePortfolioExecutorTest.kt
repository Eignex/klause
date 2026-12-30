package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.boolProblem
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.factor.bool.PseudoBoolean
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.model.PbOp
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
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
    fun `a continuous root needs just one owner for a repeated LP recipe`() {
        continuousRoot("lp-default").use {
            assertEquals(1, it.resources.slots.size)
            assertIs<MinimizeResult.Optimal>(it.minimize(ExecutionControl.Never, null))
        }
    }

    @Test
    fun `explicitly different LP recipes keep their parallel workers on a continuous root`() {
        continuousRoot("lp-default", "lp-aggressive").use {
            assertEquals(4, it.resources.slots.size)
        }
    }

    private fun continuousRoot(vararg labels: String): PortfolioInvocation {
        val source = Problem(0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val scenario = PortfolioScenario(cores = 4, arms = 4, kind = Kind.COP, engine = EngineMix.BACKTRACK,
            btPool = labels.map { label -> { BacktrackCatalog.byLabel(label) } })
        return FinitePipeline.portfolioExecutor(source.bake(), scenario, objective, null, null,
            source.prepareExecutionPlan(objective, preferFinite = true), ExecutionControl.Never)
    }

    @Test
    fun `diagnostic finite invocations should reproduce the source schedule and rewards`() {
        val weights = longArrayOf(7, 8, 9, 10, 11, 12, 13, 14, 15, 16)
        val values = longArrayOf(10, 11, 13, 14, 16, 17, 19, 20, 22, 23)
        val lits = IntArray(weights.size) { Lit.make(it, true) }
        val traces = List(2) {
            val source = boolProblem(weights.size, PseudoBoolean(weights, lits, PbOp.LE, 45L))
            val objective = LinearObjective(boolWeights = LongArray(values.size) { -values[it] })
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
