package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.ir.LinearSourceObjective
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.sourceRow
import com.eignex.klause.ir.sourceTerms
import com.eignex.klause.ir.sourceVariable
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.pipeline.finite.finiteRequest
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.prepareSource
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

@RunWith(Parameterized::class)
class LinearSourceExecutionModeTest(private val engine: FiniteEngine) {
    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "{0}")
        fun engines(): List<FiniteEngine> = listOf(FiniteEngine.LOCAL_SEARCH, FiniteEngine.ALNS)
    }

    @Test
    fun `a numerical heuristic should publish an exact rational point within the same node allowance`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 0L, 1L)),
            listOf(sourceRow(0 to 3L, lower = 1L)),
            LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, engine)

        val result = invocation.solveFinite { finiteRequest(it, engine, nodeBudget = NodeBudget(100)) }

        val outcome = assertNotNull(result.linearSource)
        val point = assertNotNull(outcome.incumbent)
        assertEquals(listOf(BigFraction.ofLong(3).reciprocal()), point.values)
        assertEquals(BigFraction.ofLong(3).reciprocal(), point.objective)
        assertTrue(point.exact)
        if (engine == FiniteEngine.LOCAL_SEARCH) assertEquals(LinearSourceConclusion.SATISFIABLE, outcome.conclusion)
        val finite = assertIs<SourceExecutionResult.Finite>(result)
        val completed = assertIs<FiniteSolveOutcome.Completed>(finite.result.outcome)
        assertTrue(completed.stats.portfolio.arms.any { it.segments > 0L })
        assertTrue(completed.stats.portfolio.arms.none { it.label.contains("exact-neighborhood") })
    }

    @Test
    fun `a numerical real source should retain heuristic execution with fixed discrete coordinates`() {
        val source = LinearSourceProblem(
            listOf(sourceVariable("x", false, 1L, 1L)), emptyList(), LinearSourceObjective(sourceTerms(0 to 1L)),
        )
        val invocation = prepareSource(source, ExecutionOperation.OPTIMIZE, engine)
        val budget = NodeBudget(32)

        val result = invocation.solveFinite { finiteRequest(it, engine, nodeBudget = budget) }

        val finite = assertIs<SourceExecutionResult.Finite>(result)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(finite.result.outcome)
        val arms = outcome.stats.portfolio.arms
        val prefix = if (engine == FiniteEngine.ALNS) "alns/" else "ls/"
        assertTrue(arms.isNotEmpty())
        assertTrue(arms.any { it.segments > 0L })
        assertTrue(arms.all { it.label.startsWith(prefix) && !it.label.contains("exact-neighborhood") })
    }
}
