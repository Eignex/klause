package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchGroup
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.finite.FinitePipeline
import com.eignex.klause.solver.pipeline.finite.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.finite.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.finite.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.finite.solve
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertTrue

class FiniteExecutionSchedulingTest {
    @Test
    fun `proof coverage controls should retain the source annotation worker`() {
        val labels = listOf(emptyList(), listOf("portfolio-proof-share=0.75")).map { settings ->
            val problem = Problem.of(1, 1, arrayOf(IntDomain(0, 1)), emptyArray())
            val hints = SearchHints(listOf(SearchGroup(intArrayOf(0), intArrayOf(0))))
            val shape = FiniteSolveShape(problem, true, false,
                LinearObjective(longArrayOf(1), longArrayOf(1)), searchHints = hints)
            val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
                shape, FiniteEngine.MIXED, presolveConfig = PresolveConfig.NONE,
                executionOptions = ExecutionOptions.parse(settings), nodeBudget = NodeBudget(8),
            )

            val completed = request.complete()

            assertEquals(FiniteSolveVerdict.OPTIMAL, completed.verdict)
            completed.stats.portfolio.arms.map { it.label }
        }

        assertTrue("bt/annotation" in labels[0])
        assertEquals(labels[0], labels[1])
    }

    @Test
    fun `typed and parsed proof shares should execute a curated finite optimization`() {
        for (options in listOf(ExecutionOptions(ExecutionOption.portfolioProofShare(0.75)),
            ExecutionOptions.parse(listOf("portfolio-proof-share=0.75")))) {
            val request = binaryMinimum(FiniteEngine.BACKTRACK, options, NodeBudget(8))

            val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

            assertIs<FiniteSolveOutcome.Completed>(result.outcome)
            assertEquals(true, result.completeSearchAdmitted)
        }
    }

    @Test
    fun `proof share should reject values outside the existing floor and full allocation`() {
        for (share in listOf(-1.0, 0.49, 1.01, Double.NaN, Double.POSITIVE_INFINITY)) {
            val request = binaryMinimum(FiniteEngine.MIXED,
                ExecutionOptions(ExecutionOption.portfolioProofShare(share)))

            assertFailsWith<PipelineConfigException> {
                FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))
            }
        }
    }

    @Test
    fun `proof share should reject explicit recipe ownership`() {
        for (selection in listOf("bt-arm=satOptimized", "arms=1", "var-selector=vsids")) {
            val request = binaryMinimum(FiniteEngine.MIXED,
                ExecutionOptions.parse(listOf("portfolio-proof-share=0.75", selection)))

            assertFailsWith<PipelineConfigException> {
                FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))
            }
        }
    }

    @Test
    fun `proof share should reject satisfaction parallel and heuristic execution`() {
        for ((optimize, cores, engine) in listOf(Triple(false, 1, FiniteEngine.MIXED),
            Triple(true, 2, FiniteEngine.MIXED), Triple(true, 1, FiniteEngine.LOCAL_SEARCH))) {
            val problem = Problem.of(0, 1, arrayOf(IntDomain(0, 1)), emptyArray())
            val shape = FiniteSolveShape(problem, optimize, false,
                LinearObjective(intCoefficients = longArrayOf(1)).takeIf { optimize })
            val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
                shape, engine, cores = cores, presolveConfig = PresolveConfig.NONE,
                executionOptions = ExecutionOptions(ExecutionOption.portfolioProofShare(0.75)),
            )

            assertFailsWith<PipelineConfigException> {
                FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))
            }
        }
    }

    // Minimizes one binary column.
    private fun binaryMinimum(engine: FiniteEngine, options: ExecutionOptions, nodeBudget: NodeBudget? = null) =
        plainRequest(Problem.of(0, 1, arrayOf(IntDomain(0, 1)), emptyArray()),
            LinearObjective(intCoefficients = longArrayOf(1)), engine, options, nodeBudget)
}
