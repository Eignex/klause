package com.eignex.klause.portfolio

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.boolProblem
import com.eignex.klause.engine.PortfolioEvent
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.concurrent.atomics.AtomicBoolean
import kotlin.concurrent.atomics.ExperimentalAtomicApi
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertIs
import kotlin.test.assertNotSame
import kotlin.test.assertTrue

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
        val worker = PortfolioWorker.of("bt", 0, solver.session(), BacktrackParams(randomSeed = 0L))

        val r = Portfolio.thompson(listOf(worker)).use { it.solve() }

        assertIs<SolveResult.Sat>(r)
        assertEquals(1, solver.opened.size)
        assertEquals(4, solver.opened.single().slices)
    }

    @Test
    fun `an ALNS invocation should release its shared native posting index`() {
        val clause = Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true)))
        val problem = Problem(2, 0, emptyArray(), listOf(clause)).bake()
        val projection = checkNotNull(PropagationProblem.forNativeWorkers(problem))
        val seed = projection.nativeWatchSeed()
        val worker = AlnsWorkerConfig(nodeBudget = NodeBudget(10))
            .materializeAlone(problem, pools = SharedPools(null, null, nativeProjection = projection))

        Portfolio.thompson(listOf(worker)).use { it.solve() }

        assertNotSame(seed, projection.nativeWatchSeed())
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
    fun `sequential solve should return unsat on an unsat problem`() {
        val problem = boolProblem(1, Clause(intArrayOf(Lit.make(0, true))), Clause(intArrayOf(Lit.make(0, false))))
        assertIs<SolveResult.Unsat>(Portfolio.thompson(btArms(problem, 2)).use { it.solve() })
    }

    // Optimum 3 at x=3, y=0.
    private fun smallMinimizationArms(): List<PortfolioWorker> {
        val problem = intProblem(
            Linear(coeffs = intArrayOf(1, 1), vars = intArrayOf(0, 1), op = LinearOp.GE, bound = 3),
            IntDomain(0, 5), IntDomain(0, 5),
        )
        return btArms(problem, 3, LinearObjective(intCoefficients = longArrayOf(1L, 2L)))
    }

    @Test
    fun `sequential minimize should exhaust a small problem and prove the optimum`() {
        val r = Portfolio.thompson(smallMinimizationArms()).use { it.minimize() }
        assertEquals(3.0, assertIs<MinimizeResult.Optimal>(r).objectiveValue)
    }

    @Test
    fun `parallel callback failure should propagate cleanly while sibling lanes conclude`() {
        class CallbackFailure : RuntimeException()
        val handles = List(4) { arm -> ScriptedSearch({ true }, start = 100.0 - arm) {} }
        val workers = handles.mapIndexed { arm, handle -> trackingWorker("arm$arm", arm, handle) }

        assertFailsWith<CallbackFailure> {
            Portfolio.thompson(workers, lanes = 4).use { portfolio ->
                portfolio.minimize { throw CallbackFailure() }
            }
        }

        for (handle in handles) {
            assertEquals(if (handle.sliceCount > 0) 1 else 0, handle.closes)
        }
    }

    @OptIn(ExperimentalAtomicApi::class)
    @Test
    fun `parallel improvement callbacks should stay ordered without holding the schedule lock`() {
        val observed = mutableListOf<Double>()
        lateinit var portfolioHandle: PortfolioMinimizeHandle
        val workers = List(2) { arm ->
            val handle = object : SlicedSearch() {
                override fun advance(slice: Slice): MinimizeResult? {
                    val value = 100.0 - sliceCount * 10.0 - arm
                    slice.publish(value)
                    return if (sliceCount >= 4) MinimizeResult.Unknown(TerminationReason.BudgetExhausted) else null
                }
            }
            trackingWorker("arm$arm", arm, handle)
        }

        Portfolio.thompson(workers, lanes = 2, baseSliceWork = 1).use { portfolio ->
            portfolioHandle = portfolio.openMinimize(ExecutionControl.Never) { improvement ->
                // Reading stats acquires Schedule.lock; PlatformMutex asserts non-reentrancy under -ea.
                portfolioHandle.stats
                observed.add(checkNotNull(improvement.result.objectiveValue))
            }
            portfolioHandle.use {
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} ?: it.finish()
            }
        }

        assertTrue(observed.isNotEmpty())
        for (i in 1 until observed.size) {
            assertTrue(observed[i] < observed[i - 1], "expected strictly decreasing improvements: $observed")
        }
    }

    @OptIn(ExperimentalAtomicApi::class)
    @Test
    fun `parallel handle disposal on retirement and reseed should not hold the schedule lock`() {
        val retiredClosed = AtomicBoolean(false)
        val reseedClosed = AtomicBoolean(false)
        lateinit var portfolioHandle: PortfolioMinimizeHandle

        val retiring = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult {
                slice.publish(10.0)
                return MinimizeResult.Unknown(TerminationReason.Unsupported)
            }

            override fun close() {
                super.close()
                portfolioHandle.stats
                retiredClosed.store(true)
            }
        }
        var generations = 0
        val reseeding = PortfolioWorker.ofMinimize(
            label = "stale",
            armId = 1,
            resumable = { _ ->
                val gen = generations++
                object : SlicedSearch() {
                    override val work: Long get() = sliceCount.toLong()
                    override fun advance(slice: Slice): MinimizeResult? {
                        if (gen == 0 && sliceCount == 1) slice.publish(5.0)
                        return if (gen >= 1 && (retiredClosed.load() || sliceCount >= 100)) {
                            MinimizeResult.Optimal(Sample(BooleanArray(0), LongArray(0)), 5.0)
                        } else {
                            null
                        }
                    }

                    override fun close() {
                        super.close()
                        if (gen == 0) {
                            portfolioHandle.stats
                            reseedClosed.store(true)
                        }
                    }
                }
            },
            improvements = { _, _, _, _ -> error("the resumable handle must run") },
        ).also { it.family = ArmFamily.LocalSearch }

        val workers = listOf(trackingWorker("retiring", 0, retiring), reseeding)
        Portfolio.thompson(workers, lanes = 2, reseedStaleThreshold = 1, baseSliceWork = 1).use { portfolio ->
            portfolioHandle = portfolio.openMinimize(ExecutionControl.Never)
            val result = portfolioHandle.use {
                it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {} ?: it.finish()
            }
            assertIs<MinimizeResult.Optimal>(result)
        }

        assertTrue(retiredClosed.load())
        assertTrue(reseedClosed.load())
    }

    @Test
    fun `diagnostic failure during claim should still dispose retired handles`() {
        class DiagnosticFailure : RuntimeException()
        val firstWitnessHandle = object : SlicedSearch() {
            override val work: Long get() = sliceCount.toLong()
            override fun advance(slice: Slice): MinimizeResult? {
                if (sliceCount == 1) slice.publish(10.0)
                return null
            }
        }
        val peerHandle = object : SlicedSearch() {
            override fun advance(slice: Slice): MinimizeResult? = null
        }
        val firstWitness = trackingWorker("first", 0, firstWitnessHandle).also {
            it.family = ArmFamily.LocalSearch
            it.firstWitnessOnly = true
        }
        val peer = trackingWorker("peer", 1, peerHandle)
        var selectedCount = 0
        val diagnostics = PortfolioDiagnostics(100) { event ->
            if (event is PortfolioEvent.Selected && ++selectedCount == 2) throw DiagnosticFailure()
        }

        assertFailsWith<DiagnosticFailure> {
            Portfolio.thompson(listOf(firstWitness, peer), baseSliceWork = 1, diagnostics = diagnostics).use {
                it.minimize()
            }
        }

        assertEquals(1, firstWitnessHandle.closes)
    }
}
