package com.eignex.klause.localsearch

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.engine.SliceAllowance
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertIs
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
    fun `work scheduled walk stops scoring when inspection charges reach child node allowance`() {
        val parent = NodeBudget(100)
        val child = parent.trackedChild(10)
        val control = LocalSearchRunControl(ExecutionControl.workScheduled(), child)
        control.finishPreparation()
        control.offer(SliceAllowance(ExecutionControl.workScheduled(), Long.MAX_VALUE, 100L, 100L), child.movesLeft())

        control.charge(9L * 4_000L)
        assertFalse(control.cancellation())
        assertFalse(control.shouldPause(0L))

        control.charge(4_000L)
        assertTrue(control.cancellation())
        assertTrue(control.shouldPause(0L))

        control.settleWork()
        assertTrue(child.exhausted())
        assertFalse(parent.exhausted())
        assertEquals(child.spent, parent.spent)

        control.allowCompletion()
        assertFalse(control.shouldPause(0L))
    }

    @Test
    fun `work scheduled walk stops when unsettled moves and inspections jointly reach node allowance`() {
        val parent = NodeBudget(100)
        val child = parent.trackedChild(10)
        val control = LocalSearchRunControl(ExecutionControl.workScheduled(), child)
        control.finishPreparation()
        control.offer(SliceAllowance(ExecutionControl.workScheduled(), Long.MAX_VALUE, 100L, 100L), child.movesLeft())

        assertFalse(control.shouldPause(4L))
        control.charge(4L * 4_000L)
        assertFalse(control.cancellation())

        control.charge(4_000L)
        assertTrue(control.cancellation())
        assertTrue(control.shouldPause(4L))
    }

    @Test
    fun `work scheduled resumable minimize respects child node allowance without draining parent`() {
        val n = 24
        val clauses = (0 until n - 1).map { i ->
            Clause(intArrayOf(Lit.make(i, true), Lit.make(i + 1, true)))
        }.toTypedArray<Factor>()
        val problem = Problem(n, 0, emptyArray(), clauses)
        val objective = LinearObjective(boolWeights = LongArray(n) { if (it % 2 == 0) 1L else -1L })
        val parent = NodeBudget(200)
        val child = parent.trackedChild(20)
        val solver = LocalSearchSolver(problem.bake())
        val params = LocalSearchParams(
            maxFlips = 10_000L,
            nodeBudget = child,
            randomSeed = 7L,
            cancellation = ExecutionControl.workScheduled(),
        )
        var outcome: MinimizeResult? = null
        solver.resumable(objective, params).use { walk ->
            while (outcome == null) {
                outcome = walk.runSlice(ExecutionControl.workScheduled(), Long.MAX_VALUE, 200L) {}
            }
        }

        assertTrue(child.exhausted())
        assertFalse(parent.exhausted())
        assertEquals(child.spent, parent.spent)
    }

    @Test
    fun `start completion witness is published even when its work exhausts the node budget`() {
        val factor = Linear.real(
            intVars = IntArray(0),
            intCoeffs = DoubleArray(0),
            realVars = intArrayOf(0),
            realCoeffs = doubleArrayOf(1.0),
            op = LinearOp.EQ,
            bound = 5.0,
        )
        val problem = Problem(
            numBoolVars = 0,
            intBounds = emptyArray(),
            factors = arrayOf(factor),
            numRealVars = 1,
            realLower = doubleArrayOf(0.0),
            realUpper = doubleArrayOf(10.0),
        )
        val objective = LinearObjective(realCoefficients = doubleArrayOf(1.0))
        val completion = CandidateCompletion { _, _ ->
            Completion.Witness(Sample(BooleanArray(0), LongArray(0), doubleArrayOf(5.0)), work = 2L)
        }
        val engine = LocalSearchEngine(LocalSearchModel.open(problem), completion = completion)
        val params = LocalSearchParams(
            maxFlips = 10L,
            nodeBudget = NodeBudget(2L),
            randomSeed = 1L,
            initialAssignment = Sample(BooleanArray(0), LongArray(0), doubleArrayOf(0.0)),
        )

        val result = engine.minimize(objective, params)

        val found = assertIs<MinimizeResult.BestFound>(result)
        assertEquals(5.0, found.objective)
    }
}
