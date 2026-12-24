package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.factor.arithmetic.Abs
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class IndependentFiniteComponentsTest {
    @Test
    fun `root pins prove fixed blocks without spending search nodes`() {
        val problem = Problem.of(2, 0, emptyArray(), arrayOf(Clause(intArrayOf(0)), Clause(intArrayOf(3))))
        val cost = LinearObjective(boolWeights = longArrayOf(3, 5))
        val shape = FiniteSolveShape(problem, true, false, cost)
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
        val shape = FiniteSolveShape(problem, true, false, cost)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, randomSeed = 17L, allSolutions = true)
        val points = ArrayList<Sample>()

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ points.add(it) }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertTrue(points.isNotEmpty())
        val scores = points.map(cost::evaluateLong)
        assertTrue(scores.zipWithNext().all { (a, b) -> b < a })
        assertEquals(12L, scores.last())
        assertEquals(listOf(2L, 0L, 0L, 3L, 3L), assertNotNull(outcome.bestSample).ints.toList())
    }

    @Test
    fun `a refuted block suppresses every partial witness`() {
        val problem = Problem.of(4, 0, emptyArray(), arrayOf(
            Clause(intArrayOf(0, 2)), Clause(intArrayOf(4, 6)), Clause(intArrayOf(5, 6)),
            Clause(intArrayOf(4, 7)), Clause(intArrayOf(5, 7)),
        ))
        val shape = FiniteSolveShape(problem, false, false, null)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, randomSeed = 17L)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ error("partial result") }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.UNSAT, outcome.verdict)
    }

    @Test
    fun `a shared variable keeps the solve whole and records detection work`() {
        val problem = Problem.of(3, 0, emptyArray(), arrayOf(Clause(intArrayOf(0, 2)), Clause(intArrayOf(3, 4))))
        val shape = FiniteSolveShape(problem, false, false, null)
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
        val shape = FiniteSolveShape(problem, true, false, cost)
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
        val shape = FiniteSolveShape(problem, false, false, null)
        val budget = NodeBudget(1L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget)

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({ error("partial result") }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.UNKNOWN, outcome.verdict)
        assertTrue(budget.exhausted())
        assertEquals(null, outcome.bestSample)
    }

    @Test
    fun `interruption after every block supplies a point retains the validated joined incumbent`() {
        val problem = Problem.of(1, 3, Array(3) { IntDomain(0, 3) }, arrayOf(
            Clause(intArrayOf(Lit.make(0, true))),
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.GE, 3),
        ))
        val cost = LinearObjective(boolWeights = longArrayOf(2), intCoefficients = longArrayOf(1, 3, 5))
        val shape = FiniteSolveShape(problem, true, false, cost)
        var stopped = false
        val points = ArrayList<Sample>()
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE,
            cancellation = ExecutionControl { stopped },
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({
            points.add(it)
            stopped = true
        }, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        val best = assertNotNull(outcome.bestSample)
        assertEquals(best, points.last())
        assertTrue(best.boolValue(0))
        assertTrue(best.intValue(0) + best.intValue(1) + best.intValue(2) >= 3L)
    }

    @Test
    fun `a hard leading block does not starve later fixed or zero-objective blocks`() {
        val problem = Problem.of(3, 8, Array(8) { IntDomain(0, 1) }, arrayOf(
            Linear(intArrayOf(2, 3, 4, 5, 6, 7, 8, 9), IntArray(8) { it }, LinearOp.LE, 20),
            Clause(intArrayOf(Lit.make(0, true))),
            Clause(intArrayOf(Lit.make(1, true), Lit.make(2, true))),
        ))
        val cost = LinearObjective(
            boolWeights = longArrayOf(0, 0, 0),
            intCoefficients = longArrayOf(-3, -4, -5, -6, -7, -8, -9, -10),
        )
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(12L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        val best = assertNotNull(outcome.bestSample)
        assertTrue(best.boolValue(0))
        assertTrue(best.boolValue(1) || best.boolValue(2))
        assertTrue(budget.spent <= budget.limit)
    }

    @Test
    fun `first-point slicing lets a second objective block find a point before proving the first`() {
        val hardWeights = intArrayOf(2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
        val problem = Problem.of(0, 12, Array(12) { IntDomain(0, 1) }, arrayOf(
            Linear(hardWeights, IntArray(10) { it }, LinearOp.LE, 25),
            Linear(intArrayOf(1, 1), intArrayOf(10, 11), LinearOp.GE, 1),
        ))
        val cost = LinearObjective(intCoefficients = longArrayOf(-3, -4, -5, -6, -7, -8, -9, -10, -11, -12, 1, 2))
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(20L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        val best = assertNotNull(outcome.bestSample)
        assertTrue(best.intValue(10) + best.intValue(11) >= 1L)
        assertTrue(budget.spent <= budget.limit)
    }

    @Test
    fun `batched fixed and root-optimal clausal blocks resolve without spending search nodes`() {
        val count = 100
        val factors = Array<Factor>(count * 2 + 1) { index ->
            when {
                index < count -> Clause(intArrayOf(Lit.make(index, true)))
                index < count * 2 -> {
                    val i = index - count
                    Clause(intArrayOf(Lit.make(i, true), Lit.make(count + i, true)))
                }
                else -> Clause(intArrayOf(Lit.make(count * 2, true), Lit.make(count * 2 + 1, true)))
            }
        }
        val weights = LongArray(count * 2 + 2) { index ->
            when {
                index < count -> 1L
                index < count * 2 -> 5L
                else -> 2L
            }
        }
        val problem = Problem.of(count * 2 + 2, 0, emptyArray(), factors)
        val cost = LinearObjective(boolWeights = weights)
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(4L)
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.FIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        val best = assertNotNull(outcome.bestSample)
        assertEquals(count.toLong() + 2L, cost.evaluateLong(best))
        assertTrue(budget.spent <= budget.limit)
    }

    @Test
    fun `non-resumable portfolio handles multi-block deadline slicing without failing on skipped setup`() {
        val problem = Problem.of(0, 4, Array(4) { IntDomain(0, 3) }, arrayOf(
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.GE, 2),
            Linear(intArrayOf(1, 1), intArrayOf(2, 3), LinearOp.GE, 2),
        ))
        val cost = LinearObjective(intCoefficients = longArrayOf(1, 2, 3, 4))
        val shape = FiniteSolveShape(problem, true, false, cost)
        val clock = TestTimeSource()
        val end = clock.markNow() + 9.seconds
        var deadlineReads = 0
        var justReadDeadline = false
        var expiredSlice = false
        val deadline = object : ExecutionControl() {
            override fun isCancelled(): Boolean {
                if (!expiredSlice && justReadDeadline && deadlineReads >= 2) {
                    expiredSlice = true
                    clock += 4.seconds
                }
                justReadDeadline = false
                return end.hasPassedNow()
            }

            override fun deadline() = end.also {
                deadlineReads++
                justReadDeadline = true
            }
        }
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 2).finiteRequest(
            shape, FiniteEngine.MIXED, presolveConfig = PresolveConfig.NONE,
            executionOptions = ExecutionOptions(ExecutionOption.reproducible(true)),
            cancellation = deadline, randomSeed = 17L,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        assertTrue(expiredSlice)
        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertEquals(8L, cost.evaluateLong(assertNotNull(outcome.bestSample)))
    }

    @Test
    fun `branch and bound hard first block yields after its first point so later blocks join`() {
        val problem = hardFirstSortedBlockProblem()
        val cost = hardFirstSortedBlockObjective()
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(6L)
        val request = SourceExecutionPolicy(portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
            executionOptions = ExecutionOptions.parse(listOf("bt-arm=lp-default")), randomSeed = 17L,
        )
        val improvements = ArrayList<Sample>()

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, { improvements.add(it.sample) }))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        val sample = assertNotNull(outcome.bestSample)
        assertEquals(sample, improvements.last())
        assertTrue(budget.spent <= budget.limit)
        assertTrue((21 until 43).sumOf { sample.intValue(it) } >= 1L)
    }

    @Test
    fun `mixed portfolio hard first block resumes across turns to complete and prove cheap blocks`() {
        val problem = hardFirstSortedBlockProblem()
        val cost = hardFirstSortedBlockObjective()
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(30L)
        val request = SourceExecutionPolicy().finiteRequest(
            shape, FiniteEngine.MIXED, presolveConfig = PresolveConfig.NONE, nodeBudget = budget, randomSeed = 17L,
        )
        val improvements = ArrayList<Sample>()

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, { improvements.add(it.sample) }))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.BEST_FOUND, outcome.verdict)
        val sample = assertNotNull(outcome.bestSample)
        assertEquals(sample, improvements.last())
        assertTrue((21 until 43).sumOf { sample.intValue(it) } >= 1L)
    }

    @Test
    fun `hard first block followed by a larger refuted block returns unsat under a node cap`() {
        val factors = ArrayList<Factor>()
        factors.addAll(circulantCoverEdges(19, 3))
        for (i in 0 until 20) {
            factors.add(Clause(intArrayOf(Lit.make(i, true), Lit.make((i + 1) % 20, true))))
        }
        factors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, true))))
        factors.add(Clause(intArrayOf(Lit.make(0, true), Lit.make(1, false))))
        factors.add(Clause(intArrayOf(Lit.make(0, false), Lit.make(1, false))))
        val problem = Problem.of(20, 19, Array(19) { IntDomain(0, 1) }, factors.toTypedArray())
        val cost = LinearObjective(boolWeights = LongArray(20) { 1L }, intCoefficients = LongArray(19) { 1L })
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(30L)
        val request = SourceExecutionPolicy(portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
            executionOptions = ExecutionOptions.parse(listOf("bt-arm=lp-default")), randomSeed = 17L,
        )

        val result = FinitePipeline.solve(
            request,
            FiniteSolveCallbacks({ error("partial sample") }, { error("partial improvement") }),
        )

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.UNSAT, outcome.verdict)
        assertTrue(budget.spent <= budget.limit)
    }

    @Test
    fun `resumed branch and bound blocks prove exact joint optimum across turns`() {
        val problem = Problem.of(0, 9, Array(9) { IntDomain(0, 1) }, arrayOf(
            Linear(intArrayOf(2, 3, 4), intArrayOf(0, 1, 2), LinearOp.LE, 5),
            Linear(intArrayOf(2, 3, 4), intArrayOf(3, 4, 5), LinearOp.LE, 5),
            Linear(intArrayOf(2, 3, 4), intArrayOf(6, 7, 8), LinearOp.LE, 5),
        ))
        val cost = LinearObjective(intCoefficients = longArrayOf(-3, -4, -7, -3, -4, -7, -3, -4, -7), constant = 5)
        val shape = FiniteSolveShape(problem, true, false, cost)
        val budget = NodeBudget(500L)
        val request = SourceExecutionPolicy(portfolioArms = 1).finiteRequest(
            shape, FiniteEngine.BACKTRACK, presolveConfig = PresolveConfig.NONE, nodeBudget = budget,
            executionOptions = ExecutionOptions.parse(listOf("bt-arm=lp-default")), randomSeed = 17L,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertEquals(FiniteSolveVerdict.OPTIMAL, outcome.verdict)
        assertEquals(-16L, cost.evaluateLong(assertNotNull(outcome.bestSample)))
    }

    @Test
    fun `independent local search blocks should keep definitional sweeps from the source invocation`() {
        val domains = arrayOf(
            IntDomain(-20, 20), IntDomain(0, 20), IntDomain(-15, 5), IntDomain(0, 15),
            IntDomain(-20, 20), IntDomain(0, 20), IntDomain(-15, 5), IntDomain(0, 15),
        )
        val problem = Problem.of(
            0,
            8,
            domains,
            arrayOf(
                Abs(0, 1),
                Linear(intArrayOf(1, -1), intArrayOf(1, 2), LinearOp.EQ, 15),
                Abs(2, 3),
                Abs(4, 5),
                Linear(intArrayOf(1, -1), intArrayOf(5, 6), LinearOp.EQ, 15),
                Abs(6, 7),
            ),
        )
        val cost = LinearObjective(intCoefficients = longArrayOf(0, 0, 0, 1, 0, 0, 0, 1))
        val hints = listOf(
            DefinitionHint.Abs(1, DefinitionHint.Operand.Variable(0)),
            DefinitionHint.Linear(2, longArrayOf(1), arrayOf(DefinitionHint.Operand.Variable(1)), -15),
            DefinitionHint.Abs(3, DefinitionHint.Operand.Variable(2)),
            DefinitionHint.Abs(5, DefinitionHint.Operand.Variable(4)),
            DefinitionHint.Linear(6, longArrayOf(1), arrayOf(DefinitionHint.Operand.Variable(5)), -15),
            DefinitionHint.Abs(7, DefinitionHint.Operand.Variable(6)),
        )
        val invocation = prepareSource(
            SourceAttachment(problem, hints),
            ExecutionOperation.OPTIMIZE,
            FiniteEngine.LOCAL_SEARCH,
            objective = cost,
        )
        val shape = invocation.finiteShape()
        val request = SourceExecutionPolicy(lpCeiling = LpConfig.OFF, portfolioArms = 1).finiteRequest(
            shape,
            FiniteEngine.LOCAL_SEARCH,
            presolveConfig = PresolveConfig.NONE,
            nodeBudget = NodeBudget(500L),
            randomSeed = 17L,
        )

        val result = FinitePipeline.solve(request, FiniteSolveCallbacks({}, {}))

        val outcome = assertIs<FiniteSolveOutcome.Completed>(result.outcome)
        assertNotNull(outcome.bestSample)
        assertEquals(0L, cost.evaluateLong(outcome.bestSample))
    }

    private fun circulantCoverEdges(size: Int, span: Int): List<Linear> = buildList {
        for (i in 0 until size) {
            for (d in 1..span) {
                add(Linear(intArrayOf(1, 1), intArrayOf(i, (i + d) % size), LinearOp.GE, 1))
            }
        }
    }

    // 21-var hard block sorts ahead of the 22-var trivial block under smallest-first ordering.
    private fun hardFirstSortedBlockProblem(): Problem = Problem.of(
        0,
        43,
        Array(43) { IntDomain(0, 1) },
        (circulantCoverEdges(21, 3) + listOf(
            Linear(IntArray(22) { 1 }, IntArray(22) { 21 + it }, LinearOp.GE, 1),
        )).toTypedArray(),
    )

    private fun hardFirstSortedBlockObjective(): LinearObjective = LinearObjective(
        intCoefficients = LongArray(43) { index -> if (index < 21) 1L else (index - 20).toLong() },
    )
}
