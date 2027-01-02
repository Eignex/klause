package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.formats.flatzinc.linearObjective
import com.eignex.klause.formats.flatzinc.parseFlatZinc
import com.eignex.klause.formats.smtlib.admitSmt
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.assertFinite
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.portfolio.withLp
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class FiniteExecutionTest {
    @Test
    fun `finite portfolio conversion should preserve a local search root proof`() {
        for (optimize in listOf(false, true)) {
            val problem = Problem.of(1, 0, emptyArray(), arrayOf(Clause(intArrayOf(0)), Clause(intArrayOf(1))))
            val objective = if (optimize) LinearObjective(boolWeights = longArrayOf(1)) else null
            val scenario = PortfolioScenario(1, 1, if (optimize) Kind.COP else Kind.CSP,
                EngineMix.LOCAL_SEARCH, seed = 17L).withLp(LpConfig.OFF)

            val verdict = FinitePipeline.portfolioExecutor(problem.bake(), scenario, objective, null)
                .use { executor ->
                    if (optimize) executor.minimize().finitePortfolioVerdict()
                    else executor.solve().finitePortfolioVerdict()
                }

            assertEquals(FiniteSolveVerdict.UNSAT, verdict, "optimize=$optimize")
        }
    }

    @Test
    fun `an unfinished finite search should retain its fixed work stop`() {
        for (engine in listOf(FiniteEngine.FIXED, FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH)) {
            val shape = FiniteSolveShape(Problem.of(2, 0, emptyArray(),
                arrayOf(Clause(intArrayOf(0, 2)))), false, false, null)
            val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
                shape, engine, presolveConfig = PresolveConfig.NONE,
                randomSeed = 17L, nodeBudget = NodeBudget(0L),
            )

            val completed = request.complete()

            assertEquals(FiniteSolveVerdict.UNKNOWN, completed.verdict, "$engine")
            assertEquals(TerminationReason.BudgetExhausted, completed.terminationReason, "$engine")
        }
    }

    @Test
    fun `fixed optimization should keep the annotated value order after a solution`() {
        val program = parseFlatZinc(
            "var 0..2: a; var 0..2: b; constraint int_lin_le([1,1], [a,b], 3); " +
                "solve :: int_search([a,b], input_order, indomain_max, complete) minimize a;",
        )
        val shape = FiniteSolveShape(program.problem, true, false, program.linearObjective(),
            searchHints = assertNotNull(program.searchHints))
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE,
        )
        val points = ArrayList<List<Long>>()

        FinitePipeline.solve(request, FiniteSolveCallbacks({ points += listOf(it.intValue(0), it.intValue(1)) }, {}))

        assertEquals(listOf(listOf(2L, 1L), listOf(1L, 2L), listOf(0L, 2L)), points.distinct())
    }

    @Test
    fun `a mixed request with only heuristic arms should retain its resolved admission`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool) (assert b)").source, engine = FiniteEngine.MIXED,
        )
        val request = SourceExecutionRequest(invocation, ExecutionOptions(
            ExecutionOption.backtrackArms(0), ExecutionOption.localSearchArms(1), ExecutionOption.sourceArm(false),
        ))

        val result = SourceSetup.execute(request)
        val finite = assertFinite(result)

        assertEquals(false, finite.completeSearchAdmitted)
        assertEquals(false, result.completeSearchAdmitted)
        assertEquals(FiniteSolveVerdict.SAT, assertIs<FiniteSolveOutcome.Completed>(finite.outcome).verdict)
    }

    @Test
    fun `containing cancellation before preparation should not invent a worker admission`() {
        val invocation = prepareSource(
            admitSmt("(declare-const b Bool) (assert b)").source, engine = FiniteEngine.MIXED,
        )
        var cancelled = false
        val request = SourceExecutionRequest(invocation, ExecutionOptions(), cancellation =
            ExecutionControl { cancelled })
        cancelled = true

        val result = SourceSetup.execute(request)
        val finite = assertFinite(result)

        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(finite.outcome).verdict)
        assertNull(result.completeSearchAdmitted)
    }
}
