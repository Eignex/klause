package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class IndependentFiniteComponentsTest {
    @Test
    fun `root pins prove fixed blocks without spending search nodes`() {
        val problem = Problem.of(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(0)), Clause(intArrayOf(3))))
        val cost = LinearObjective(boolWeights = longArrayOf(3, 5))
        val shape = FiniteSolveShape(problem, true, false, null, cost, null, null)
        val budget = NodeBudget(1L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertTrue(!budget.exhausted())
        assertEquals(3L, cost.evaluateLong(assertNotNull(outcome.bestSample)))
    }

    @Test
    fun `reporting improvements joins two local optima with one offset and an unconstrained cost`() {
        val problem = Problem.of(0, 5, Array(5) { IntDomain(0, 3) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(2, 0), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(3, 1), LinearOp.GE, 3),
        ))
        val cost = LinearObjective(intCoefficients = longArrayOf(1, 3, 4, 2, -1), constant = 7)
        val shape = FiniteSolveShape(problem, true, false, null, cost, null, null)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, randomSeed = 17L, allSolutions = true)
        val points = ArrayList<Sample>()

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ points.add(it) }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertEquals(12L, cost.evaluateLong(points.single()))
        assertEquals(listOf(2L, 0L, 0L, 3L, 3L), assertNotNull(outcome.bestSample).ints.toList())
    }

    @Test
    fun `a refuted block suppresses every partial witness`() {
        val problem = Problem.of(4, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(0, 2)), Clause(intArrayOf(4, 6)), Clause(intArrayOf(5, 6)),
            Clause(intArrayOf(4, 7)), Clause(intArrayOf(5, 7)),
        ))
        val shape = FiniteSolveShape(problem, false, false, null, null, null, null)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, randomSeed = 17L)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ error("partial result") }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.UNSAT, outcome.verdict)
    }

    @Test
    fun `a shared variable keeps the solve whole and records detection work`() {
        val problem = Problem.of(3, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(3, 4))))
        val shape = FiniteSolveShape(problem, false, false, null, null, null, null)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val report = assertNotNull(result.preparation.presolve?.components)
        assertEquals(1, report.blocks)
        assertTrue(report.detectionWork > 0)
        assertEquals(FiniteSolveVerdict.SAT, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
    }

    @Test
    fun `branch and bound blocks cannot renew the parent node allowance`() {
        val problem = Problem.of(0, 6, Array(6) { IntDomain(0, 1) }, arrayOf(
            Linear(intArrayOf(2, 3, 4), intArrayOf(0, 1, 2), LinearOp.LE, 5),
            Linear(intArrayOf(2, 3, 4), intArrayOf(3, 4, 5), LinearOp.LE, 5),
        ))
        val cost = LinearObjective(intCoefficients = longArrayOf(-3, -4, -7, -3, -4, -7))
        val shape = FiniteSolveShape(problem, true, false, null, cost, null, null)
        val budget = NodeBudget(1L)
        val request = SourceExecutionPolicy(portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
            executionOptions = ExecutionOptions.parse(listOf("bt-arm=lp-default")), randomSeed = 17L,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        assertTrue(budget.spent <= budget.limit)
        assertEquals(FiniteSolveVerdict.UNKNOWN, assertIs<FiniteSolveOutcome.Completed>(result.outcome).verdict)
    }

    @Test
    fun `an exhausted shared allowance cannot publish a partial point`() {
        val problem = Problem.of(4, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(4, 6))))
        val shape = FiniteSolveShape(problem, false, false, null, null, null, null)
        val budget = NodeBudget(1L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ error("partial result") }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.UNKNOWN, outcome.verdict)
        assertTrue(budget.exhausted())
        assertEquals(null, outcome.bestSample)
    }
}
