package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.selector.FirstFailComparisonClauses
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainMinSubstitutedTrue
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioInvocation
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.withLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.Bits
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
            btPool = labels.map { label -> { BacktrackCatalog.byLabel(label) } }).withLp()
        return FinitePipeline.portfolioExecutor(source.bake(), scenario, objective, null, null,
            source.prepareExecutionPlan(objective, preferFinite = true), ExecutionControl.Never)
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
        assertSame(prepared, invocation.preparedPlan.planIdentity)
        assertTrue(witness.intValue(0) in 1L..2L)
    }

    @Test
    fun `presolve backtrack edits should apply to built first fail arms without setting btEdit`() {
        val source = Problem(
            2,
            0,
            emptyArray(),
            arrayOf(
                Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
                Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))),
            ),
        )
        val prepared = source.prepareExecutionPlan(preferFinite = true)
        val substituted = Bits(2).apply { set(0) }
        val scenario = PortfolioScenario(
            cores = 1,
            arms = 1,
            kind = Kind.CSP,
            engine = EngineMix.BACKTRACK,
            btPool = listOf { BacktrackCatalog.byLabel("first-fail") },
        )
        val presolveEdit = { params: BacktrackParams ->
            if (params.variableSelector is FirstFailComparisonClauses && params.valueSelector === IndomainMin) {
                params.copy(valueSelector = IndomainMinSubstitutedTrue(substituted))
            } else {
                params
            }
        }

        val result = FinitePipeline.portfolioExecutor(
            source.bake(), scenario, null, null, null, prepared, ExecutionControl.Never,
            presolveBtEdit = presolveEdit,
        ).use { it.solve(ExecutionControl.Never) }

        val witness = assertIs<SolveResult.Sat>(result).assignment
        assertTrue(witness.boolValue(0))
    }

    @Test
    fun `none relaxation should not be silently upgraded to LP in portfolio executor`() {
        val source = Problem(0, 0, emptyArray(), emptyArray(), numRealVars = 1,
            realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(1.0))
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val scenario = PortfolioScenario(cores = 1, arms = 1, kind = Kind.COP, engine = EngineMix.BACKTRACK,
            btPool = listOf { BacktrackCatalog.byLabel("lp-default") })

        val result = FinitePipeline.portfolioExecutor(
            source.bake(), scenario, objective, null, null,
            source.prepareExecutionPlan(objective, preferFinite = true), ExecutionControl.Never,
        ).use { it.minimize(ExecutionControl.Never, null) }

        assertFalse(result is MinimizeResult.Optimal)
    }
}
