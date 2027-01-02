package com.eignex.klause.backtrack

import com.eignex.klause.engine.ReseedGuard
import com.eignex.klause.engine.SlicePreparation
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.lp.bounding.LpBacktrackConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.resources.THEORY_WORK_PER_NODE
import com.eignex.klause.solver.search.ComponentResult
import com.eignex.klause.solver.search.MeteredSearchComponent
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ResumableMinimizePreparationTest {
    @Test
    fun `a preparation time boundary should publish no incumbent before resuming`() {
        val fixture = FiniteCutoffKnapsackFixture
        val samples = mutableListOf<MinimizeResult.WithSample>()
        BacktrackSolver(fixture.problem).resumable(fixture.objective, fixture.params).use { search ->
            val paused = search.runSlice(ExecutionControl.Never, 0L, 100L, samples::add)

            assertNull(paused)
            assertTrue(search.preparationPending)
            val guard = assertIs<ReseedGuard>(search)
            assertFalse(guard.canReseed)
            assertTrue(samples.isEmpty())
            val result = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L, samples::add),
            )
            assertEquals(-4.0, result.objective)
            assertFalse(search.preparationPending)
            assertTrue(guard.canReseed)
        }
    }

    @Test
    fun `preparation slices should preserve the optimum and propagation work`() {
        val problem = Problem(
            0,
            1,
            arrayOf(IntDomain(0, 1)),
            Array(2048) { Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1) },
        ).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(randomSeed = 0L, relaxation = LpBacktrackConfig(lpPlan = LpPlan()))
        val solver = BacktrackSolver(problem)
        val whole = solver.resumable(objective, params).use {
            assertIs<MinimizeResult.Optimal>(it.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {})
        }
        solver.resumable(objective, params).use { search ->
            var terminal: MinimizeResult? = null
            var preparationPauses = 0
            var slices = 0
            while (terminal == null && slices++ < 100) {
                val before = search.work
                terminal = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) {}
                assertTrue(search.work >= before)
                if (search.preparationPending && search.work > 0L) preparationPauses++
            }

            assertTrue(preparationPauses > 0)
            assertEquals(whole.objective, assertIs<MinimizeResult.Optimal>(terminal).objective)
            assertEquals(whole.stats.search.propagationWork, search.stats.search.propagationWork)
        }
    }

    @Test
    fun `a component finishing at the work limit should resume with its completed root`() {
        val component = object : MeteredSearchComponent {
            override var nativeWork = 0L

            override fun initialize(context: SearchContext): ComponentResult {
                nativeWork += THEORY_WORK_PER_NODE
                return if (context.cancelled()) ComponentResult.Indeterminate else ComponentResult.Consistent
            }
        }
        val fixture = FiniteCutoffKnapsackFixture
        val params = fixture.params.copy(componentFactory = { listOf(component) })
        BacktrackSolver(fixture.problem).resumable(fixture.objective, params).use { search ->
            assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L) { })
            val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { }

            assertEquals(-4.0, assertIs<MinimizeResult.Optimal>(result).objective)
        }
    }

    @Test
    fun `an installation failure should close the retained handle`() {
        val fixture = FiniteCutoffKnapsackFixture
        val search = BacktrackSolver(fixture.problem).resumable(
            fixture.objective,
            fixture.params.copy(assumptions = Assumptions.None.withInt(Int.MAX_VALUE, 1)),
        )

        assertFailsWith<IndexOutOfBoundsException> {
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { }
        }

        assertFalse(search.preparationPending)
        assertFailsWith<IllegalStateException> {
            search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { }
        }
        search.close()
    }

    @Test
    fun `a construction refutation should preserve shared cutoff result semantics`() {
        val problem = intProblem(Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, -1), IntDomain(0, 1)).bake()
        val objective = LinearObjective(intCoefficients = longArrayOf(1L))
        val params = BacktrackParams(randomSeed = 0L, objectiveBoundSupplier = { 0.0 })
        BacktrackSolver(problem).resumable(objective, params).use { search ->
            val result = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { }

            assertEquals(TerminationReason.SearchExhausted, assertIs<MinimizeResult.Unknown>(result).reason)
            assertEquals(result, search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { })
        }
    }

    @Test
    fun `cancellation at installation handoff should leave search for a later slice`() {
        val fixture = FiniteCutoffKnapsackFixture
        BacktrackSolver(fixture.problem).resumable(fixture.objective, fixture.params).use { search ->
            val samples = mutableListOf<MinimizeResult.WithSample>()
            val token = ExecutionControl { !search.preparationPending }

            val paused = search.runSlice(token, Long.MAX_VALUE, -1L, samples::add)

            assertNull(paused)
            assertFalse(search.preparationPending)
            val preparation = assertIs<SlicePreparation>(search)
            assertTrue(preparation.slicePreparationOnly)
            assertEquals(0.0, search.stats.search.nodes.sum)
            assertEquals(0.0, search.stats.lp.solves.sum)
            assertTrue(samples.isEmpty())
            val result = assertIs<MinimizeResult.Optimal>(
                search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L, samples::add),
            )
            assertEquals(-4.0, result.objective)
            assertFalse(preparation.slicePreparationOnly)
        }
    }
}
