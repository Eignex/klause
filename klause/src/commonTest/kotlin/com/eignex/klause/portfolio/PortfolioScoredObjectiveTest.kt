package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.brute.BruteForceParams
import com.eignex.klause.brute.BruteForceSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.Move
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.Assignment
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.solver.objective.BoundedObjective
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.ObjectiveBox
import com.eignex.klause.solver.objective.ObjectiveScorer
import com.eignex.klause.solver.objective.OptimalityGap
import com.eignex.klause.solver.objective.SelectiveObjective
import com.eignex.klause.solver.objective.WideScore
import com.eignex.klause.solver.objective.numericalSemantics
import com.eignex.klause.solver.pipeline.PipelineConfigException
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PortfolioScoredObjectiveTest {
    // x + y <= 5 leaves (2, 3) and (3, 2) as the two assignments whose product is 6.
    private val grid = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
        Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 5),
    )).bake()

    private val linearOnly = setOf(
        "bt/core-guided", "bt/lp-lbtree", "bt/objective-guided",
        "ls/probsat/plain", "ls/probsat-bandit/fixed", "ls/fjump/fixed",
    )

    @Test
    fun `a mixed pool should prove the brute force optimum of a caller score`() {
        val objective = Objective(::productScore)
        val reference = assertIs<MinimizeResult.Optimal>(BruteForceSolver(grid).minimize(objective, BruteForceParams()))

        val result = minimize(objective, PortfolioScenario.sequential(Kind.COP))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertEquals(reference.objective, optimal.objective)
        assertContentEquals(reference.sample.ints, optimal.sample.ints)
    }

    @Test
    fun `a mixed pool should prove the exact optimum among scores that tie in binary64`() {
        val objective = WideScore { productScore(it).toLong() }

        val result = minimize(objective, PortfolioScenario.sequential(Kind.COP))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        assertContentEquals(longArrayOf(2, 3), optimal.sample.ints)
        assertEquals(objective.exact(2L), optimal.exactObjective)
    }

    @Test
    fun `an exhausted peer should not close the pool above an exactly better point`() {
        val objective = WideScore { productScore(it).toLong() }
        val scorer = ObjectiveScorer.of(objective)
        val runnerUp = Sample(BooleanArray(0), longArrayOf(3, 2))
        val found = scripted(scorer, 0, MinimizeResult.BestFound(runnerUp, objective.exact(3L).toDouble(),
            TerminationReason.BudgetExhausted))
        val complete = PortfolioWorker.of(
            "complete", 1, BacktrackSolver(grid).session(), BacktrackParams(randomSeed = 0L), scorer,
            withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
        ).also { it.controlsObjectiveCutoff = true }

        val result = Portfolio.thompson(listOf(found, complete)).use { it.minimize(ExecutionControl.Never) }

        assertEquals(objective.exact(2L), assertIs<MinimizeResult.Optimal>(result).exactObjective)
    }

    @Test
    fun `a pool over a model with a feasibility tolerance should report no exact score`() {
        val problem = Problem(0, 1, arrayOf(IntDomain(0, 3)), emptyArray(), semantics = numericalSemantics).bake()
        val workers = PortfolioBuilder.build(problem, PortfolioScenario.sequential(Kind.COP), WideScore())

        val result = Portfolio.thompson(workers).use { it.minimize(ExecutionControl.Never) }

        assertNull(assertIs<MinimizeResult.WithSample>(result).exactObjective)
    }

    @Test
    fun `a refused optimum should never be published`() {
        val objective = selecting { it.intValue(0) != 2L }
        val published = mutableListOf<Double>()

        val result = Portfolio.thompson(PortfolioBuilder.build(grid, PortfolioScenario.sequential(Kind.COP), objective))
            .use { run -> run.minimize(ExecutionControl.Never) { published += checkNotNull(it.result.objectiveValue) } }

        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(result).objective)
        assertTrue(published.isNotEmpty() && published.all { it >= 3.0 }, "$published")
    }

    @Test
    fun `an objective that refuses every feasible point should end the run without a refutation`() {
        val result = minimize(selecting { false }, PortfolioScenario.sequential(Kind.COP))

        assertEquals(TerminationReason.SolutionsRejected, assertIs<MinimizeResult.Unknown>(result).reason)
    }

    @Test
    fun `a model without feasible points should be refuted`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 3) }, arrayOf(
            Linear(intArrayOf(2, 2), intArrayOf(0, 1), LinearOp.EQ, 5),
        )).bake()

        val workers = PortfolioBuilder.build(problem, PortfolioScenario.sequential(Kind.COP), Objective(::productScore))
        val result = Portfolio.thompson(workers).use { it.minimize(ExecutionControl.Never) }

        assertIs<MinimizeResult.Infeasible>(result)
    }

    @Test
    fun `a score that reads a real variable should leave its best point unproved`() {
        val mixed = Problem(
            numBoolVars = 0, numIntVars = 1, intDomains = arrayOf(IntDomain(0, 3)), factors = emptyArray(),
            numRealVars = 1, realLower = doubleArrayOf(0.0), realUpper = doubleArrayOf(10.0),
        ).bake()
        val workers = PortfolioBuilder.build(mixed,
            PortfolioScenario.sequential(Kind.COP, EngineMix.BACKTRACK, arms = 1),
            Objective { it.intValue(0) - it.reals[0] })

        val result = Portfolio.thompson(workers).use { it.minimize(ExecutionControl.Never) }

        assertIs<MinimizeResult.BestFound>(result)
    }

    @Test
    fun `a run under an optimality gap should report a bound no score undercuts`() {
        val gap = OptimalityGap(OptimalityTolerance(SemanticRational.of(bigIntOf(2))))
        val objective = object : BoundedObjective {
            override fun evaluate(sample: Sample): Double = sample.intValue(0).toDouble()
            override fun lowerBound(box: ObjectiveBox): Double = box.intLowerBound(0).toDouble()
        }

        val result = minimize(objective, PortfolioScenario.sequential(Kind.COP).copy(optimalityGap = gap))

        val optimal = assertIs<MinimizeResult.Optimal>(result)
        val bound = optimal.gapBound ?: optimal.objective
        assertTrue(bound <= 0.0 && optimal.objective - bound <= 2.0, "${optimal.objective} over $bound")
    }

    @Test
    fun `an exhausted peer should prove the incumbent another arm published`() {
        val objective = Objective(::productScore)
        val scorer = ObjectiveScorer.of(objective)
        val point = Sample(BooleanArray(0), longArrayOf(2, 3))
        val found = scripted(scorer, 0, MinimizeResult.BestFound(point, 2.0, TerminationReason.BudgetExhausted))
        val complete = PortfolioWorker.of(
            "complete", 1, BacktrackSolver(grid).session(), BacktrackParams(randomSeed = 0L), scorer,
            withBound = { p, supplier -> p.copy(objectiveBoundSupplier = supplier) },
        ).also { it.controlsObjectiveCutoff = true }

        val result = Portfolio.thompson(listOf(found, complete)).use { it.minimize(ExecutionControl.Never) }

        assertEquals(2.0, assertIs<MinimizeResult.Optimal>(result).objective)
    }

    @Test
    fun `a worker wrapped around a session should minimize a caller score`() {
        val worker = PortfolioWorker.of("ls", 0, LocalSearchSolver(grid).session(),
            LocalSearchParams(randomSeed = 1L, maxFlips = 200L), Objective(::productScore))

        val streamed = worker.improvements({ Double.POSITIVE_INFINITY }, ExecutionControl.Never).last()
        val sliced = checkNotNull(worker.newResumableSearch { Double.POSITIVE_INFINITY }).use {
            it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }

        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(streamed).objective)
        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(sliced).objective)
    }

    @Test
    fun `workers wrapped around one caller score should not form a pool`() {
        val objective = Objective(::productScore)
        val workers = List(2) {
            PortfolioWorker.of("bt", it, BacktrackSolver(grid).session(), BacktrackParams(randomSeed = 0L), objective)
        }

        assertFailsWith<IllegalArgumentException> { Portfolio.thompson(workers) }
    }

    @Test
    fun `a rejection beside a pooled incumbent should prove nothing`() {
        val scorer = ObjectiveScorer.of(Objective(::productScore))
        val point = Sample(BooleanArray(0), longArrayOf(3, 2))
        val found = scripted(scorer, 0, MinimizeResult.BestFound(point, 3.0, TerminationReason.BudgetExhausted))
        val rejected = scripted(scorer, 1, MinimizeResult.Unknown(TerminationReason.SolutionsRejected))
            .also { it.controlsObjectiveCutoff = true }

        val result = Portfolio.thompson(listOf(found, rejected)).use { it.minimize(ExecutionControl.Never) }

        assertEquals(3.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `a claimed value should be accepted only when it is the score of its point`() {
        val objective = Objective(::productScore)
        val point = Sample(BooleanArray(0), longArrayOf(3, 2))

        for ((claimed, accepted) in listOf(3.0 to true, 1.0 to false)) {
            val worker = scripted(ObjectiveScorer.of(objective), 0,
                MinimizeResult.BestFound(point, claimed, TerminationReason.BudgetExhausted))
                .bindEvidence(ModelIdentity.of(grid, objective))

            val result = Portfolio.thompson(listOf(worker)).use { it.minimize(ExecutionControl.Never) }

            assertEquals(accepted, result is MinimizeResult.BestFound, "$claimed: $result")
        }
    }

    @Test
    fun `an exception from the objective should end the run`() {
        var calls = 0
        val objective = Objective { sample ->
            if (++calls == 3) error("caller failure")
            productScore(sample)
        }

        val failure = assertFailsWith<IllegalStateException> {
            minimize(objective, PortfolioScenario.sequential(Kind.COP))
        }

        assertEquals("caller failure", failure.message)
    }

    @Test
    fun `curated pools should seat no arm that needs a linear objective`() {
        for (engine in EngineMix.entries) {
            val workers = PortfolioBuilder.build(grid,
                PortfolioScenario.sequential(Kind.COP, engine, arms = 16), Objective(::productScore))

            assertTrue(workers.none { it.label in linearOnly }, "$engine: ${workers.map { it.label }}")
            workers.forEach { it.close() }
        }
    }

    @Test
    fun `naming an arm that needs a linear objective should be rejected`() {
        val local = PortfolioScenario.sequential(Kind.COP, EngineMix.LOCAL_SEARCH, arms = 1)
        val complete = PortfolioScenario.sequential(Kind.COP, EngineMix.BACKTRACK, arms = 1)
        val scenarios = listOf(
            local.copy(lsPool = listOf { LocalSearchCatalog.byLabel("probsat/plain") }),
            complete.copy(btPool = listOf { BacktrackCatalog.byLabel("core-guided") }),
            complete.copy(btPool = listOf { BacktrackCatalog.byLabel("objective-guided") }),
        )

        for (scenario in scenarios) {
            assertFailsWith<PipelineConfigException> {
                PortfolioBuilder.build(grid, scenario, Objective(::productScore))
            }
        }
        assertFailsWith<PipelineConfigException> {
            PortfolioBuilder.buildExplicit(grid, listOf("fjump/fixed"), 0, Kind.COP,
                objective = Objective(::productScore))
        }
    }

    @Test
    fun `an explicit pool of every local search arm should leave out the linear ones`() {
        val workers = PortfolioBuilder.buildExplicit(grid, listOf("all"), 1, Kind.COP,
            objective = Objective(::productScore))

        assertTrue(workers.any { it.label == "ls/cbls/fixed" } && workers.none { it.label in linearOnly })
        workers.forEach { it.close() }
    }

    @Test
    fun `a linear guide beside a caller score should be rejected`() {
        val guide = object : IncrementalObjective {
            override fun evaluate(sample: Sample): Double = productScore(sample)
            override fun deltaIfApplied(assignment: Assignment, move: Move): Double = 0.0
        }

        assertFailsWith<IllegalArgumentException> {
            PortfolioBuilder.build(grid, PortfolioScenario.sequential(Kind.COP), Objective(::productScore), guide)
        }
    }

    private fun minimize(objective: Objective, scenario: PortfolioScenario): MinimizeResult =
        Portfolio.thompson(PortfolioBuilder.build(grid, scenario, objective))
            .use { it.minimize(ExecutionControl.Never) }

    private fun selecting(admitted: (Sample) -> Boolean) = object : SelectiveObjective {
        override fun evaluate(sample: Sample): Double = productScore(sample)
        override fun admits(sample: Sample): Boolean = admitted(sample)
    }

    private fun scripted(scorer: ObjectiveScorer, armId: Int, result: MinimizeResult): PortfolioWorker =
        PortfolioWorker.of("scripted", armId, TrackingResumableOptimizer(TrackingResumableSearch(result)).session(),
            BacktrackParams(randomSeed = 0L), scorer)
}

// Minimized at (2, 3) with score 2; the runner-up is (3, 2) with score 3.
private fun productScore(sample: Sample): Double {
    val miss = sample.intValue(0) * sample.intValue(1) - 6
    return (miss * miss + sample.intValue(0)).toDouble()
}
