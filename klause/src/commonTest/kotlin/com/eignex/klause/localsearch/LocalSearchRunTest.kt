package com.eignex.klause.localsearch

import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LocalSearchRunTest {
    @Test
    fun `scheduled slices should retain the configured native instruction price`() {
        val control = LocalSearchRunControl(ExecutionControl.Never)
        control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 7L, 10L, 1.5), Long.MAX_VALUE)

        assertFalse(control.shouldPause(9L))
        assertTrue(control.shouldPause(10L))
        assertEquals(6L, control.work)
    }

    @Test
    fun `inspection overspend should be repaid before later node slices search`() {
        val control = LocalSearchRunControl(ExecutionControl.Never)
        control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1L, 1L), Long.MAX_VALUE)
        control.charge(12_000L)
        assertTrue(control.shouldPause(0L))

        control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1L, 1L), Long.MAX_VALUE)
        assertFalse(control.hasSliceAllowance)
        control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1L, 1L), Long.MAX_VALUE)
        assertFalse(control.hasSliceAllowance)
        control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, 1L, 1L), Long.MAX_VALUE)

        assertTrue(control.hasSliceAllowance)
        assertFalse(control.shouldPause(0L))
    }

    @Test
    fun `native instruction slices should retain their grant despite inspection work`() {
        for (repair in listOf(false, true)) {
            val control = LocalSearchRunControl(ExecutionControl.Never)
            control.offer(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L, 2L), Long.MAX_VALUE)

            if (repair) control.repairWork.charge(256_000L) else control.charge(20_000L)

            assertFalse(control.shouldPause(1L))
            assertTrue(control.shouldPause(2L))
            assertEquals(2L, control.instructions)
        }
    }

    @Test
    fun `an incumbent consumer failure should close the walk and release the solver`() {
        val solver = LocalSearchSolver(Problem(0, 0, emptyArray(), emptyArray()).bake())
        val params = LocalSearchParams(maxFlips = 1L, randomSeed = 7L)
        val walk = solver.resumable(LinearObjective(), params)

        assertFailsWith<IllegalArgumentException> {
            walk.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) { throw IllegalArgumentException("consumer") }
        }

        val next = solver.resumableSolve(params)
        walk.close()
        assertFailsWith<IllegalStateException> { solver.resumableSolve(params) }
        assertFailsWith<IllegalStateException> {
            walk.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L) {}
        }
        assertIs<SolveResult.Sat>(next.runSlice(ExecutionControl.Never, Long.MAX_VALUE, -1L))
        next.close()
    }

    @Test
    fun `work scheduled slices should cancel scoring when inspection budget is exhausted`() {
        val control = LocalSearchRunControl(ExecutionControl.Never)
        control.offer(SliceAllowance(ExecutionControl.workScheduled(), Long.MAX_VALUE, 1L, 100L), 100L)

        assertFalse(control.cancellation())
        control.charge(4_000L)

        assertTrue(control.inspectionBudgetExhausted)
        assertTrue(control.cancellation())
        assertEquals(1L, control.auxiliaryWork)
    }

    @Test
    fun `lifetime cancellation after a pause should finish resumable runs while global token stays live`() {
        val pairs = listOf(0 to 1, 0 to 2, 0 to 3, 1 to 2, 1 to 3, 2 to 3)
        val problem = Problem(
            0,
            4,
            Array(4) { IntDomain(0, 2) },
            pairs.map { (a, b) -> Linear(intArrayOf(1, -1), intArrayOf(a, b), LinearOp.NE, 0) }.toTypedArray(),
        )
        var stopped = false
        val params = LocalSearchParams(maxFlips = 100L, randomSeed = 7L)
            .withLifetimeCancellation(ExecutionControl { stopped })

        LocalSearchEngine(LocalSearchModel.open(problem)).resumableSolve(params).use { solve ->
            assertNull(solve.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L, 1L)))
            stopped = true
            val ended = assertIs<SolveResult.Unknown>(
                solve.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L, 10L)),
            )
            assertEquals(TerminationReason.Cancelled, ended.reason)
            assertTrue(solve.isDone)
        }

        stopped = false
        val objective = LinearObjective(intCoefficients = longArrayOf(1, 1, 1, 1))
        LocalSearchEngine(LocalSearchModel.open(problem)).resumable(objective, params).use { opt ->
            assertNull(opt.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L, 1L)) {})
            stopped = true
            val ended = assertIs<MinimizeResult.Unknown>(
                opt.runSlice(SliceAllowance(ExecutionControl.Never, Long.MAX_VALUE, -1L, 10L)) {},
            )
            assertEquals(TerminationReason.Cancelled, ended.reason)
            assertTrue(opt.isDone)
        }
    }
}
