package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.ResumableSearch
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.SlicePausableSearch
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.bandit.univariate.MultiArmedBandit
import com.eignex.kumulant.bandit.univariate.UCB1
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TestTimeSource

class PortfolioTest {
    @Test
    fun `probe weights should redistribute the fixed initial pool budget`() {
        val eligible = listOf(0, 1, 2)
        val uniform = eligible.map { initialProbeFraction(it, eligible, intArrayOf()) }

        val weighted = eligible.map { initialProbeFraction(it, eligible, intArrayOf(3, 1, 1)) }

        assertEquals(1.0, uniform.sum(), 1e-12)
        assertEquals(1.0, weighted.sum(), 1e-12)
        assertTrue(weighted[0] > uniform[0])
        assertTrue(weighted.drop(1).all { it < uniform[0] })
    }

    @Test
    fun `sequential solve should return sat on a satisfiable problem`() {
        val r = Portfolio.thompson(btArms(exactlyOneOver(4), 3)).use { it.solve() }
        val sat = assertIs<SolveResult.Sat>(r)
        assertEquals(1, sat.assignment.bools.count { it })
    }

    @Test
    fun `a satisfaction arm should resume one handle across its segments`() {
        val solver = CountingResumableSolver(slicesToVerdict = 4)
        val worker = PortfolioWorker.of("bt", 0, solver.session(), BacktrackParams())

        val r = Portfolio.thompson(listOf(worker)).use { it.solve() }

        assertIs<SolveResult.Sat>(r)
        assertEquals(1, solver.opened.size)
        assertEquals(4, solver.opened.single().slices)
    }

    @Test
    fun `a resumed local search arm should respect session pins`() {
        val session = LocalSearchSolver(Problem(1, 0, emptyArray(), emptyArray()).bake()).session()
        session.push(Assumptions(bools = mapOf(0 to true)))
        val worker = PortfolioWorker.of(
            "ls",
            0,
            session,
            LocalSearchParams(initialAssignment = Sample(booleanArrayOf(false), longArrayOf()), randomSeed = 3L),
        )

        val result = Portfolio.thompson(listOf(worker)).use { it.solve() }

        assertTrue(assertIs<SolveResult.Sat>(result).assignment.bools[0])
    }

    @Test
    fun `replicas of one arm should be reported under numbered labels`() {
        val workers = List(3) { index ->
            PortfolioWorker.of("bt", index, CountingResumableSolver(slicesToVerdict = 20).session(), BacktrackParams())
        }

        val r = Portfolio.thompson(workers).use { it.solve() }

        assertEquals(listOf("bt", "bt#2", "bt#3"), r.stats.portfolio.arms.map { it.label })
    }

    @Test
    fun `sequential solve should return unsat on an unsat problem`() {
        val problem = Problem(
            numBoolVars = 1,
            numIntVars = 0,
            intDomains = emptyArray(),
            factors = arrayOf<Factor>(
                Clause(intArrayOf(Lit.make(0, true))),
                Clause(intArrayOf(Lit.make(0, false))),
            ),
        )
        assertIs<SolveResult.Unsat>(Portfolio.thompson(btArms(problem, 2)).use { it.solve() })
    }

    @Test
    fun `sequential minimize should exhaust a small problem and prove the optimum`() {
        // Optimum 3 at x=3, y=0.
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            factors = arrayOf<Factor>(
                Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 3),
            ),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1L, 2L))
        val r = Portfolio.thompson(btArms(problem, 3, obj)).use { it.minimize() }
        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(r).objectiveValue)
    }

    @Test
    fun `the ordinary handle should resume with a startup improvement`() {
        val objective = LinearObjective(intCoefficients = longArrayOf(1))
        val first = Sample(booleanArrayOf(), longArrayOf(4))
        val improved = Sample(booleanArrayOf(), longArrayOf(2))
        val bounds = ArrayList<Double>()
        var bound: () -> Double = { error("worker has not opened") }
        val tracker = TrackingResumableSearch(null,
            incumbent = MinimizeResult.BestFound(first, 4.0, TerminationReason.BudgetExhausted),
            onRun = { bounds += bound() })
        val worker = PortfolioWorker.of("ordinary", 0, TrackingResumableOptimizer(locallyPausable(tracker)).session(),
            BacktrackParams(), objective, withBound = { params, read -> params.also { bound = read } })
            .also { it.controlsObjectiveCutoff = true }
        val startup = PortfolioStartup("components", 4L) { standing, _ ->
            assertEquals(4L, standing?.intValue(0))
            MinimizeResult.BestFound(improved, 2.0, TerminationReason.BudgetExhausted)
        }

        val result = Portfolio.thompson(listOf(worker)).use {
            it.minimize(ExecutionControl { bounds.size == 2 }, null, PortfolioIncumbents.exact(objective),
                startup = startup)
        }

        assertEquals(listOf(Double.POSITIVE_INFINITY, 2.0), bounds)
        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `a startup first incumbent should retain a restarting worker`() {
        val improved = Sample(booleanArrayOf(), longArrayOf())
        var slices = 0
        val tracker = TrackingResumableSearch(null, onRun = { slices++ })
        val handle = object : ResumableSearch by tracker {
            override val work: Long get() = slices.toLong()
        }
        val worker = trackingWorker("ordinary", 0, locallyPausable(handle)).also {
            it.controlsObjectiveCutoff = true
            it.restartingSearch = true
        }
        val startup = PortfolioStartup("components", 4L, pauseForWork = { it >= 1L }) { standing, _ ->
            assertNull(standing)
            MinimizeResult.BestFound(improved, 2.0, TerminationReason.BudgetExhausted)
        }

        val result = Portfolio.thompson(listOf(worker), reseedStaleThreshold = 1).use {
            it.minimize(ExecutionControl { slices == 2 }, null, PortfolioIncumbents.floating(), startup = startup)
        }

        assertEquals(1, tracker.closes)
        assertEquals(2.0, assertIs<MinimizeResult.BestFound>(result).objective)
    }

    @Test
    fun `private startup time should not be charged to the ordinary worker`() {
        val clock = TestTimeSource()
        val settled = ArrayList<Long>()
        var slices = 0
        val handle = ScriptedSearch({ false }) {
            slices++
            clock += 10.milliseconds
        }
        val worker = trackingWorker("ordinary", 0, locallyPausable(handle)).also { it.controlsObjectiveCutoff = true }
        val startup = PortfolioStartup("components", 1L) { _, _ ->
            clock += 100.milliseconds
            MinimizeResult.BestFound(Sample(booleanArrayOf(), longArrayOf()), 2.0, TerminationReason.BudgetExhausted)
        }

        Portfolio.thompson(listOf(worker), onProgress = {
            if (it is PortfolioEvent.Progressed) settled += it.progress.nanos
        }).also { it.runTimeSource = clock }.use {
            it.minimize(ExecutionControl { slices == 2 }, { clock += 50.milliseconds },
                PortfolioIncumbents.floating(), startup = startup)
        }

        assertEquals(listOf(10.milliseconds.inWholeNanoseconds, 10.milliseconds.inWholeNanoseconds), settled)
    }

    private fun locallyPausable(handle: ResumableSearch): SlicePausableSearch =
        object : SlicePausableSearch, ResumableSearch by handle {
            override fun runSlice(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? = handle.runSlice(global, sliceMillis, sliceNodes, onIncumbent)

            override fun runSliceWithPause(
                global: ExecutionControl,
                sliceMillis: Long,
                sliceNodes: Long,
                pause: Cancellation,
                onIncumbent: (MinimizeResult.WithSample) -> Unit,
            ): MinimizeResult? =
                if (pause.isCancelled()) null else runSlice(global, sliceMillis, sliceNodes, onIncumbent)
        }

    @Test
    fun `any kumulant policy should also prove the optimum`() {
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(0, 5), IntDomain(0, 5)),
            factors = arrayOf<Factor>(
                Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 3),
            ),
        )
        val obj = LinearObjective(intCoefficients = longArrayOf(1L, 2L))
        val arms = btArms(problem, 3, obj)
        val r = Portfolio(arms, MultiArmedBandit(arms.size, UCB1(), Random(0))).use { it.minimize() }
        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(r).objectiveValue)
    }
}
