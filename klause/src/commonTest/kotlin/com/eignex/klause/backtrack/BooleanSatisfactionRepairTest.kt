package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.InputOrder
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.portfolio.BooleanProofScheduler
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.RepairSearchStep
import com.eignex.klause.solver.SolveResult
import com.eignex.klause.solver.evidence.SourceCondition
import com.eignex.klause.solver.evidence.SourceRevision
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.search.BooleanProofContext
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BooleanSatisfactionRepairTest {
    private val guarded = Problem(5, 0, emptyArray(), Array(8) { mask ->
        Clause(intArrayOf(Lit.make(0, true)) +
            IntArray(3) { bit -> Lit.make(bit + 2, mask and (1 shl bit) != 0) })
    }).bake()

    private val problem = Problem(2, 0, emptyArray(), arrayOf(
        Clause(intArrayOf(Lit.make(0, true), Lit.make(1, true))),
    )).bake()

    @Test
    fun `sibling queries should preserve their scope across restarts`() {
        for (native in listOf(false, true)) {
            BacktrackSolver(guarded).openBooleanProof(restartingParams(native)).use { search ->
                val refuted = search.query(mapOf(0 to false))
                assertNull(refuted.sample)
                assertEquals(TerminationReason.SearchExhausted, refuted.reason)
                assertTrue(search.stats.search.restarts.sum > 0.0)

                for (value in listOf(false, true)) {
                    val sibling = search.query(mapOf(0 to true, 2 to value))

                    val sample = assertNotNull(sibling.sample)
                    assertTrue(sample.boolValue(0))
                    assertEquals(value, sample.boolValue(2))
                }
            }
        }
    }

    @Test
    fun `a retained task root should preserve a feasible sibling after scoped refutation`() {
        for (native in listOf(false, true)) {
            BacktrackSolver(guarded).openBooleanProof(restartingParams(native)).use { search ->
                search.begin(Assumptions(bools = mapOf(1 to true)), Long.MAX_VALUE,
                    Double.POSITIVE_INFINITY, ExecutionControl.Never)
                assertNull(search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 1L).reason)
                assertTrue(search.retainPartition(assertNotNull(search.splitLiteral())))
                val refuted = search.runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5000L)
                assertNull(refuted.sample)
                assertEquals(TerminationReason.SearchExhausted, refuted.reason)
                assertTrue(search.stats.search.restarts.sum > 0.0)

                val sibling = search.query(mapOf(0 to true, 1 to true, 2 to false))

                val sample = assertNotNull(sibling.sample)
                assertTrue(sample.boolValue(0))
                assertTrue(sample.boolValue(1))
                assertFalse(sample.boolValue(2))
            }
        }
    }

    @Test
    fun `an unpinned first query should remain reusable after completion`() {
        for (native in listOf(false, true)) {
            BacktrackSolver(problem).openBooleanProof(BacktrackParams(
                randomSeed = 0L,
                nativeSat = native,
            )).use { search ->
                val first = search.query(emptyMap())
                val sample = assertNotNull(first.sample)
                assertTrue(sample.boolValue(0) || sample.boolValue(1))

                val refuted = search.query(mapOf(0 to false, 1 to false))

                assertNull(refuted.sample)
                assertEquals(TerminationReason.SearchExhausted, refuted.reason)
            }
        }
    }

    @Test
    fun `a root witness should survive an exhausted containing quota`() {
        for (native in listOf(false, true)) {
            val budget = NodeBudget(0L)
            val params = BacktrackParams(randomSeed = 0L, nativeSat = native, nodeBudget = budget)
            BacktrackSolver(problem).openBooleanProof(params).use { search ->
                val result = search.query(mapOf(0 to true, 1 to false))

                assertTrue(assertNotNull(result.sample).boolValue(0))
                assertEquals(0L, budget.spent)
                assertEquals(0.0, search.stats.search.nodes.sum)
            }
        }
    }

    @Test
    fun `sibling queries should reuse constructor root work`() {
        BacktrackSolver(problem).openBooleanProof(BacktrackParams(randomSeed = 0L, nativeSat = false)).use { search ->
            val root = search.stats.search.rootPropagationWork.sum
            assertTrue(root > 0.0)
            for (value in listOf(false, true)) {
                search.query(mapOf(0 to value))
            }

            assertEquals(root, search.stats.search.rootPropagationWork.sum)
        }
    }

    @Test
    fun `an exhausted containing quota should not spend another decision after reseeding`() {
        val contradiction = Problem(4, 0, emptyArray(), Array(8) { mask ->
            Clause(IntArray(3) { bit -> Lit.make(bit + 1, mask and (1 shl bit) != 0) })
        }).bake()
        for (native in listOf(false, true)) {
            val budget = NodeBudget(1L)
            val params = BacktrackParams(randomSeed = 0L, nativeSat = native, nodeBudget = budget)
            BacktrackSolver(contradiction).openBooleanProof(params).use { search ->
                for (value in listOf(false, true)) {
                    val result = search.query(mapOf(0 to value))

                    assertNull(result.sample)
                    assertEquals(TerminationReason.BudgetExhausted, result.reason)
                    assertEquals(1L, budget.spent)
                    assertEquals(1.0, search.stats.search.nodes.sum)
                }
            }
        }
    }

    @Test
    fun `a cancelled condition should not prevent a later sibling query`() {
        for (native in listOf(false, true)) {
            BacktrackSolver(problem).openBooleanProof(BacktrackParams(
                randomSeed = 0L,
                nativeSat = native,
            )).use { search ->
                val cancelled = search.query(mapOf(0 to false), ExecutionControl { true })
                assertNull(cancelled.sample)
                assertEquals(TerminationReason.Cancelled, cancelled.reason)

                val sibling = search.query(mapOf(0 to true, 1 to false))

                assertTrue(assertNotNull(sibling.sample).boolValue(0))
            }
        }
    }

    @Test
    fun `finite objective cutoffs should decline instead of being ignored`() {
        BacktrackSolver(problem).openBooleanProof(BacktrackParams(randomSeed = 0L)).use { search ->
            assertFailsWith<IllegalArgumentException> {
                search.begin(Assumptions.None, Long.MAX_VALUE, 0.0, ExecutionControl.Never)
            }
        }
    }

    @Test
    fun `direct satisfaction tasks should recover lost coverage before reporting source exhaustion`() {
        val contradiction = Problem(5, 0, emptyArray(), Array(8) { mask ->
            Clause(IntArray(3) { bit -> Lit.make(bit + 2, mask and (1 shl bit) != 0) })
        }).bake()
        val context = BooleanProofContext(SourceScope(SourceRevision("fixture", "exact-cnf")), "identity:0")
        val params = List(2) { BacktrackParams(randomSeed = 0L, nativeSat = false) }
        BooleanProofScheduler(contradiction, context, listOf(0, 1), params, true).use { scheduler ->
            val paused = scheduler.runSlice(0, ExecutionControl.Never, Long.MAX_VALUE, 1L)
            assertNull(paused.reason)
            scheduler.loseWorker(0)
            repeat(4) { scheduler.runSlice((it + 1) % 2, ExecutionControl.Never, Long.MAX_VALUE, 5000L) }
            val result = scheduler.run(ExecutionControl.Never, 0L)

            assertTrue(result is SolveResult.Unsat)
            assertEquals(4, scheduler.completed)
            assertTrue(scheduler.nativeCoverageComplete)
        }
    }

    @Test
    fun `direct satisfaction tasks should retain caller pins and checked witnesses`() {
        val pins = mapOf(1 to false)
        val context = BooleanProofContext(SourceScope(SourceRevision("fixture", "exact-cnf"),
            SourceCondition(bools = pins)), "identity:0")
        val params = BacktrackParams(randomSeed = 0L, assumptions = Assumptions(bools = pins))
        BooleanProofScheduler(problem, context, listOf(0), listOf(params), true).use { scheduler ->
            val result = scheduler.run(ExecutionControl.Never, 10000L)

            val sample = (result as SolveResult.Sat).assignment
            assertTrue(sample.boolValue(0))
            assertFalse(sample.boolValue(1))
            assertEquals(1, scheduler.completed)
            assertFalse(scheduler.nativeCoverageComplete)
        }
    }

    private fun restartingParams(native: Boolean) = BacktrackParams(randomSeed = 0L, nativeSat = native,
        lubyRestartBase = 1L, variableSelector = InputOrder, valueSelector = IndomainMin)

    private fun BooleanSatisfactionRepair.query(
        pins: Map<Int, Boolean>,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): RepairSearchStep {
        begin(Assumptions(bools = pins), Long.MAX_VALUE, Double.POSITIVE_INFINITY, cancellation)
        return runSlice(ExecutionControl.Never, Long.MAX_VALUE, 5000L)
    }
}
