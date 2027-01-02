package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.UnresolvedRealLeafFixture
import com.eignex.klause.backtrack.selector.IndomainMax
import com.eignex.klause.backtrack.selector.IndomainMiddle
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.engine.PortfolioLifecycleKind
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.ResumableSolver
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.lp.bounding.withExactLp
import com.eignex.klause.propagation.bake
import com.eignex.klause.realProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.MinimizeResult.WithSample
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.util.ExecutionControl
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertSame
import kotlin.test.assertTrue
import kotlin.time.AbstractLongTimeSource
import kotlin.time.ComparableTimeMark
import kotlin.time.Duration
import kotlin.time.DurationUnit
import kotlin.time.TestTimeSource

@OptIn(ExperimentalAtomicApi::class)
class PortfolioLanesTest {
    @Test
    fun `a lane should rethrow the original error when arm failure reporting runs out of heap`() {
        val reportingFailure = OutOfMemoryError("failure while rendering the arm diagnostic")
        val original = object : Error() {
            override val message: String get() = throw reportingFailure
        }
        val handle = TrackingResumableSearch(null, onRun = { throw original })
        val portfolio = Portfolio.thompson(listOf(trackingWorker("failing", 0, handle)))

        val failure = assertFailsWith<Error> { portfolio.minimize() }

        assertTrue(original === failure)
        assertSame(reportingFailure, failure.suppressedExceptions.single())
    }

    @Test
    fun `a segment failure should remain primary when lane accounting fails`() {
        val original = IllegalStateException("segment failure")
        val accountingFailure = OutOfMemoryError("failure while closing the segment clock")
        var failNextRead = false
        val clock = object : AbstractLongTimeSource(DurationUnit.NANOSECONDS) {
            override fun read(): Long {
                if (failNextRead) {
                    failNextRead = false
                    throw accountingFailure
                }
                return 0L
            }
        }
        val handle = TrackingResumableSearch(null, closeFailure = "close failure")
        val portfolio = Portfolio.thompson(
            listOf(trackingWorker("failing", 0, handle)),
            onProgress = {
                if (it is PortfolioEvent.Lifecycle && it.kind == PortfolioLifecycleKind.FIRST_QUERY) {
                    failNextRead = true
                    throw original
                }
            },
        ).also { it.runTimeSource = clock }

        val failure = assertFailsWith<Throwable> { portfolio.minimize() }

        assertSame(original, failure)
        assertSame(accountingFailure, failure.suppressedExceptions[0])
        assertIs<IllegalStateException>(failure.suppressedExceptions[1])
        assertEquals(1, handle.closes)
    }

    @Test
    fun `a lane's unbounded ray should end the minimize`() {
        // x in [0,3], r >= 0 with x - r <= 1: minimizing -r descends without limit.
        val problem = realProblem(
            Linear(longArrayOf(1L), intArrayOf(0), doubleArrayOf(-1.0), intArrayOf(0), LinearOp.LE, 1L),
            intDomains = arrayOf(IntDomain(0, 3)),
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(Double.POSITIVE_INFINITY),
        ).bake()
        val objective = LinearObjective(realCoefficients = doubleArrayOf(-1.0))
        val workers = List(2) { index ->
            PortfolioWorker.of(
                "backtrack#$index",
                index,
                BacktrackSolver.withExactLp(problem).session(),
                BacktrackParams(randomSeed = 0L),
                objective,
            )
        }

        val result = Portfolio.thompson(workers, lanes = workers.size).use { it.minimize() }

        assertTrue(assertIs<MinimizeResult.Unbounded>(result).direction.single().signum() > 0)
    }

    @Test
    fun `every slice a lane runs should receive the run deadline`() {
        val problem = intColumns(IntDomain(0, 3)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val clock = TestTimeSource()
        val deadline = clock.markNow() + Duration.parse("1h")
        val runs = listOf<(Portfolio) -> Unit>(
            { it.solve(ExecutionControl.until(deadline)) },
            { it.minimize(ExecutionControl.until(deadline)) },
        )
        for (run in runs) {
            val seen = ArrayList<ComparableTimeMark?>()
            val bt = BacktrackSolver(problem)
            val recording = object : ResumableSolver<BacktrackParams>, ResumableOptimizer<BacktrackParams> {
                override val problem = bt.problem

                override fun solve(params: BacktrackParams): SolveResult = bt.solve(params)

                override fun samples(params: BacktrackParams) = bt.samples(params)

                override fun enumerate(params: BacktrackParams) = bt.enumerate(params)

                override fun minimize(objective: Objective, params: BacktrackParams) =
                    bt.minimize(objective, params)

                override fun resumableSolve(params: BacktrackParams): ResumableSolve {
                    val handle = bt.resumableSolve(params)
                    return object : ResumableSolve by handle {
                        override fun runSlice(global: ExecutionControl, sliceMillis: Long, sliceNodes: Long) =
                            handle.runSlice(global, sliceMillis, sliceNodes).also { seen += global.deadline() }
                    }
                }

                override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
                    val handle = bt.resumable(objective, params)
                    return object : ResumableSearch by handle {
                        override fun runSlice(
                            global: ExecutionControl,
                            sliceMillis: Long,
                            sliceNodes: Long,
                            onIncumbent: (MinimizeResult.WithSample) -> Unit,
                        ) = handle.runSlice(global, sliceMillis, sliceNodes, onIncumbent)
                            .also { seen += global.deadline() }
                    }
                }
            }
            val worker =
                PortfolioWorker.of("recording", 0, recording.session(),
                    BacktrackParams(randomSeed = 0L), objective = objective)

            Portfolio.thompson(listOf(worker)).apply { runTimeSource = clock }.use(run)

            assertTrue(seen.isNotEmpty() && seen.all { it == deadline }, "$seen")
        }
    }

    @Test
    fun `parallel real unresolved arms should not prove infeasibility or optimality`() {
        for (withIncumbent in listOf(false, true)) {
            val fixtures = List(2) { UnresolvedRealLeafFixture(withIncumbent) }
            val workers = fixtures.mapIndexed { index, fixture -> fixture.worker("real#$index", index) }
            Portfolio.thompson(workers, lanes = workers.size).use { portfolio ->
                var offers = 0
                val result = portfolio.minimize { offers++ }
                if (withIncumbent) {
                    fixtures.first().assertIncumbent(assertIs<MinimizeResult.BestFound>(result).sample)
                    assertEquals(1, offers)
                } else {
                    assertIs<MinimizeResult.Unknown>(result)
                    assertEquals(0, offers)
                }
                fixtures.forEach { it.assertVisitedLeaves() }
            }
        }
    }

    @Test
    fun `budget-capped workers should never upgrade the incumbent to a false optimal`() {
        val problem = intColumns(IntDomain(0, 1000))
        val obj = LinearObjective(intCoefficients = longArrayOf(1L))
        val workers = List(2) { i ->
            PortfolioWorker.of(
                "bt#$i",
                i,
                BacktrackSolver(problem.bake()).session(),
                BacktrackParams(
                    randomSeed = i.toLong(),
                    maxDecisions = 4,
                    variableSelector = InputOrder,
                    valueSelector = if (i == 0) IndomainMax else IndomainMiddle,
                ),
                objective = obj,
            ) { params, supplier ->
                params.copy(objectiveBoundSupplier = supplier)
            }
        }
        Portfolio.thompson(workers, lanes = workers.size).use { p ->
            assertIs<MinimizeResult.BestFound>(p.minimize())
            Unit
        }
    }

    @Test
    fun `parallel minimize should return the optimum with a sample that realises it`() {
        val workers = List(3) { i -> smallCopWorker("bt#$i", i) }
        Portfolio.thompson(workers, lanes = workers.size).use { p ->
            val r = p.minimize()
            val ws = assertIs<WithSample>(r)
            assertEquals(3.0, ws.objectiveValue)
            assertEquals(3.0, ws.sample.ints[0] * 1.0 + ws.sample.ints[1] * 2.0)
        }
    }

    @Test
    fun `an attributed improvement should carry the producing worker's arm id`() {
        val workers = List(3) { i -> smallCopWorker("bt#$i", i) }
        val byLabel = workers.associate { it.label to it.armId }
        val seen = mutableListOf<AttributedImprovement>()
        Portfolio.thompson(workers, lanes = workers.size).use { p -> p.minimize(onImprovement = { seen += it }) }
        assertTrue(seen.isNotEmpty())
        assertTrue(seen.all { it.armId == byLabel[it.workerLabel] })
    }

    @Test
    fun `improvements reported across lanes should never include a losing arm's stale incumbent`() {
        // Racing arms can each beat the bound they last read; only the one installing the new best may emit.
        val workers = List(4) { i -> smallCopWorker("bt#$i", i) }
        val objectives = ArrayList<Double>()
        Portfolio.thompson(workers, lanes = workers.size).use { p ->
            p.minimize(onImprovement = { objectives += assertIs<WithSample>(it.result).objectiveValue })
        }
        assertTrue(objectives.isNotEmpty())
        assertTrue(
            objectives.zipWithNext().all { (prev, next) -> next < prev },
            "$objectives",
        )
    }

    private fun smallCopWorker(label: String, armId: Int): PortfolioWorker {
        val problem = intProblem(
            Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 3),
            IntDomain(0, 5), IntDomain(0, 5),
        )
        return PortfolioWorker.of(
            label,
            armId,
            BacktrackSolver(problem.bake()).session(),
            BacktrackParams(randomSeed = 0L),
            objective = LinearObjective(intCoefficients = longArrayOf(1L, 2L)),
        ) { params, supplier -> params.copy(objectiveBoundSupplier = supplier) }
    }
}
