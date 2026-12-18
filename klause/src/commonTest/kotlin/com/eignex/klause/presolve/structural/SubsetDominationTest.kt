package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveContext
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.Presolver
import com.eignex.klause.propagation.bake
import com.eignex.klause.solver.result.PresolveInvocationOutcome
import com.eignex.klause.solver.result.PresolveLane
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SubsetDominationTest {
    @Test
    fun `uniform support widths should skip comparisons on either side of the old row cap`() {
        for (count in listOf(1_500, 1_501)) {
            val problem = Problem(0, count * 2, Array(count * 2) { IntDomain(0, 1) },
                List(count) { Linear(intArrayOf(1, 1), intArrayOf(it * 2, it * 2 + 1), LinearOp.LE, 1) })
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
            val budget = PresolveBudget(Long.MAX_VALUE)

            val dropped = SubsetDomination().removeDominatedOnMatrix(
                matrix, matrix.newCursor(), budget.orSpent(ExecutionControl.Never),
            )

            val call = budget.invocations.single()
            assertFalse(dropped)
            assertEquals(count, matrix.liveSlotCount)
            assertEquals(PresolveInvocationOutcome.ELIGIBILITY_SKIP, call.outcome)
            assertEquals(count * 100L, call.work)
            assertEquals(budget.spent(), call.work)
        }
    }

    @Test
    fun `indexed subsets should remain productive above the old row cap`() {
        val count = 1_600
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, count + 2, Array(count + 2) { IntDomain(0, 1) },
            listOf(small, large) + List(count) { Linear(intArrayOf(1), intArrayOf(it + 2), LinearOp.LE, 0) })
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), budget.orSpent(ExecutionControl.Never),
        )

        val call = budget.invocations.single()
        assertTrue(dropped)
        assertFalse(matrix.isLive(1))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(problem.factors.filter { it !== large }, reduced.factors.toList())
        assertEquals(PresolveInvocationOutcome.CHANGED, call.outcome)
        assertEquals(1, call.input.factors - call.output.factors)
        assertTrue(call.work < count * 120L)
        assertEquals(budget.spent(), call.work)
    }

    @Test
    fun `subset implication should use the signed maximum over extra columns`() {
        val small = Linear(intArrayOf(1, 1), intArrayOf(1, 3), LinearOp.LE, 3)
        for (bound in 11..12) {
            val large = Linear(intArrayOf(2, 3, -5, 3, 0), intArrayOf(0, 1, 2, 3, 4), LinearOp.LE, bound)
            val problem = Problem(0, 5, Array(5) { IntDomain(1, 4) }, arrayOf(small, large),
                openIntLo = booleanArrayOf(false, true, false, false, true))
            val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

            val dropped = SubsetDomination().removeDominatedOnMatrix(
                matrix, matrix.newCursor(), ExecutionControl.Never,
            )

            assertEquals(bound == 12, dropped)
            val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
            assertEquals(if (bound == 12) listOf(small) else problem.factors.toList(), reduced.factors.toList())
        }
    }

    @Test
    fun `an extra column open on either side should prevent a subset drop`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, arrayOf(small, large),
            openIntLo = booleanArrayOf(false, true))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), ExecutionControl.Never,
        )

        assertFalse(dropped)
        assertEquals(2, matrix.liveSlotCount)
    }

    @Test
    fun `overflow in extra activity should prevent a subset drop even when later terms cancel it`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(1, 1, 1, -1), intArrayOf(0, 1, 2, 3), LinearOp.LE, 2)
        val high = IntDomain(Long.MAX_VALUE, Long.MAX_VALUE)
        val problem = Problem(0, 4, arrayOf(IntDomain(0, 1), high, IntDomain(2, 2), high), listOf(small, large))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), ExecutionControl.Never,
        )

        assertFalse(dropped)
        assertEquals(2, matrix.liveSlotCount)
    }

    @Test
    fun `unrelated rows should not repeat completed comparisons`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 0)
        val extra = Linear(intArrayOf(1), intArrayOf(2), LinearOp.LE, 0)
        val problem = Problem(0, 3, Array(3) { IntDomain(0, 1) }, listOf(small, large))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        val first = state.removeDominatedOnMatrix(matrix, cursor, token)
        matrix.addRow(PresolveMatrixCodec.rowFromLinear(extra), origin = extra, foldSingleVar = false)
        val second = state.removeDominatedOnMatrix(matrix, cursor, token)

        assertFalse(first)
        assertFalse(second)
        assertEquals(3, matrix.liveSlotCount)
        assertEquals(listOf(PresolveInvocationOutcome.COMPLETE_MISS, PresolveInvocationOutcome.ELIGIBILITY_SKIP),
            budget.invocations.map { it.outcome })
        assertEquals(budget.spent(), budget.invocations.sumOf { it.work })
    }

    @Test
    fun `changed bounds rows and dominators should invalidate completed misses`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 0)
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large))
        for (index in 0..2) {
            val matrix = assertNotNull(PresolveMatrixCodec.load(source, foldSingleVar = false))
            val cursor = matrix.newCursor()
            val state = SubsetDomination()
            val budget = PresolveBudget(Long.MAX_VALUE)
            val token = budget.orSpent(ExecutionControl.Never)
            assertFalse(state.removeDominatedOnMatrix(matrix, cursor, token))

            when (index) {
                0 -> matrix.tightenIntUpper(1, 0L)
                1 -> matrix.replaceRow(
                    1,
                    PresolveMatrixCodec.rowFromLinear(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)),
                    foldSingleVar = false,
                )
                else -> matrix.replaceRow(
                    0,
                    PresolveMatrixCodec.rowFromLinear(Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 0)),
                    foldSingleVar = false,
                )
            }

            val dropped = state.removeDominatedOnMatrix(matrix, cursor, token)

            assertEquals(index != 2, dropped)
            assertEquals(if (index == 2) 2 else 1, matrix.liveSlotCount)
            assertEquals(if (index == 2) PresolveInvocationOutcome.COMPLETE_MISS else PresolveInvocationOutcome.CHANGED,
                budget.invocations.last().outcome)
        }
    }

    @Test
    fun `a new related dominator should not repeat a completed pair`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val tighter = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large))
        val changed = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large, tighter))

        val coldMatrix = assertNotNull(PresolveMatrixCodec.load(changed, foldSingleVar = false))
        val coldBudget = PresolveBudget(Long.MAX_VALUE)
        assertTrue(
            SubsetDomination().removeDominatedOnMatrix(
                coldMatrix, coldMatrix.newCursor(), coldBudget.orSpent(ExecutionControl.Never),
            ),
        )
        val coldWork = coldBudget.invocations.single().work

        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)
        assertFalse(state.removeDominatedOnMatrix(matrix, cursor, token))

        matrix.addRow(PresolveMatrixCodec.rowFromLinear(tighter), origin = tighter, foldSingleVar = false)
        val dropped = state.removeDominatedOnMatrix(matrix, cursor, token)

        assertTrue(dropped)
        assertEquals(listOf(small, tighter), assertNotNull(PresolveMatrixCodec.materialize(matrix)).factors.toList())
        assertEquals(PresolveInvocationOutcome.CHANGED, budget.invocations.last().outcome)
        assertTrue(budget.invocations.last().work < coldWork)
    }

    @Test
    fun `bounded scans should resume untested pairs and skip after completion`() {
        val count = 128
        val problem = Problem(0, count * 3 + 4, Array(count * 3 + 4) { IntDomain(0, 1) },
            List(count) { Linear(intArrayOf(1, 1), intArrayOf(0, it + 1), LinearOp.LE, 0) } +
                List(count) {
                    Linear(intArrayOf(1, 1, 1), intArrayOf(0, count + it + 1, 2 * count + it + 1),
                        LinearOp.LE, 0)
                } +
                Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, count * 3 + 1, count * 3 + 2, count * 3 + 3),
                    LinearOp.LE, 0))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        repeat(3) {
            assertFalse(state.removeDominatedOnMatrix(matrix, cursor, token))
        }

        val calls = budget.invocations
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.COMPLETE_MISS,
            PresolveInvocationOutcome.ELIGIBILITY_SKIP), calls.map { it.outcome })
        assertTrue(calls.all { it.work <= 700_000L })
        assertTrue(calls[1].work < calls[0].work)
        assertTrue(calls[2].work < calls[1].work)
        assertEquals(budget.spent(), calls.sumOf { it.work })
    }

    @Test
    fun `removing a wider row should not rescan unchanged smaller pairs`() {
        val count = 64
        val rows = List(count) { Linear(intArrayOf(1, 1), intArrayOf(0, it + 1), LinearOp.LE, 0) } +
            List(count) {
                Linear(intArrayOf(1, 1, 1), intArrayOf(0, count + it + 1, 2 * count + it + 1),
                    LinearOp.LE, 0)
            }
        val wide = Linear(intArrayOf(1, 1, 1, 1), intArrayOf(0, count * 3 + 1, count * 3 + 2, count * 3 + 3),
            LinearOp.LE, 0)
        val domains = Array(count * 3 + 4) { IntDomain(0, 1) }
        val source = Problem(0, domains.size, domains, rows + wide)
        val matrix = assertNotNull(PresolveMatrixCodec.load(source, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination()
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)
        assertFalse(state.removeDominatedOnMatrix(matrix, cursor, token))

        matrix.tombstone(rows.size)
        val dropped = state.removeDominatedOnMatrix(matrix, cursor, token)

        assertFalse(dropped)
        assertEquals(rows.size, matrix.liveSlotCount)
        assertEquals(PresolveInvocationOutcome.ELIGIBILITY_SKIP, budget.invocations.last().outcome)
        assertTrue(budget.invocations.last().work < 35_000L)
    }

    @Test
    fun `bounded calls should resume row normalization until the comparison drops its target`() {
        val count = 14
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, count + 2, Array(count + 2) { IntDomain(0, 1) },
            listOf(small, large) + List(count) { Linear(intArrayOf(1), intArrayOf(it + 2), LinearOp.LE, 0) })
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination(visitCap = 80)
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)

        val first = state.removeDominatedOnMatrix(matrix, cursor, token)
        val second = state.removeDominatedOnMatrix(matrix, cursor, token)

        val calls = budget.invocations
        assertFalse(first)
        assertTrue(second)
        assertFalse(matrix.isLive(1))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(matrix))
        assertEquals(problem.factors.filter { it !== large }, reduced.factors.toList())
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.CHANGED),
            calls.map { it.outcome })
        assertTrue(calls[1].work < calls[0].work)
        assertEquals(budget.spent(), calls.sumOf { it.work })
    }

    @Test
    fun `a dominator replaced after an interrupted normalization should not supply a drop`() {
        val count = 14
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val loose = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val unary = List(count) { Linear(intArrayOf(1), intArrayOf(it + 2), LinearOp.LE, 0) }
        val domains = Array(count + 2) { IntDomain(0, 1) }
        val source = Problem(0, count + 2, domains, listOf(small, large) + unary)
        val matrix = assertNotNull(PresolveMatrixCodec.load(source, foldSingleVar = false))
        val cursor = matrix.newCursor()
        val state = SubsetDomination(visitCap = 80)
        val budget = PresolveBudget(Long.MAX_VALUE)
        val token = budget.orSpent(ExecutionControl.Never)
        assertFalse(state.removeDominatedOnMatrix(matrix, cursor, token))

        matrix.replaceRow(0, PresolveMatrixCodec.rowFromLinear(loose), origin = loose, foldSingleVar = false)
        val dropped = state.removeDominatedOnMatrix(matrix, cursor, token)

        assertFalse(dropped)
        assertEquals(count + 2, matrix.liveSlotCount)
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.COMPLETE_MISS),
            budget.invocations.map { it.outcome })
    }

    @Test
    fun `cancellation should retain completed drops and report interruption`() {
        val count = 200
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = Problem(0, count + 1, Array(count + 1) { IntDomain(0, 1) },
            listOf(small) + List(count) { Linear(intArrayOf(1, 1), intArrayOf(0, it + 1), LinearOp.LE, 1) })
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(35_000L)

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), budget.orSpent(ExecutionControl.Never),
        )

        val call = budget.invocations.single()
        assertTrue(dropped)
        assertTrue(matrix.isLive(0))
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, call.outcome)
        assertTrue(call.input.factors - call.output.factors in 1 until count)
        assertEquals(budget.spent(), call.work)
    }

    @Test
    fun `a cancelled scan should publish no unfinished analysis`() {
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(
            Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0),
            Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1),
        ))
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(Long.MAX_VALUE)

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), budget.orSpent(ExecutionControl { true }),
        )

        assertFalse(dropped)
        assertEquals(2, matrix.liveSlotCount)
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, budget.invocations.single().outcome)
        assertEquals(0L, budget.spent())
    }

    @Test
    fun `cheap duplicate drops should not change subset cost or yield in either lane`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)
        val large = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 2) }, listOf(small, large, large))
        for (lane in PresolveLane.entries) {
            val budget = PresolveBudget(Long.MAX_VALUE)
            val token = budget.orSpent(ExecutionControl.Never)
            val context = PresolveContext(presolveBudget = budget)
            val config = PresolveConfig.parse("off,+subsume")

            when (lane) {
                PresolveLane.SOURCE -> Presolver.runSource(problem, config, context, token)
                PresolveLane.FINITE -> Presolver.run(problem.bake(), config, context, token)
            }

            val calls = budget.invocations.filter { it.pass == "subsume-subset" }
            assertEquals(PresolveInvocationOutcome.CHANGED, budget.invocations.first { it.pass == "subsume" }.outcome)
            assertEquals(listOf(PresolveInvocationOutcome.COMPLETE_MISS, PresolveInvocationOutcome.ELIGIBILITY_SKIP),
                calls.map { it.outcome })
            assertTrue(calls.all { it.lane == lane && it.input.factors == it.output.factors })
            assertEquals(budget.spent(),
                budget.invocations.sumOf { it.work } + budget.preparationStages.sumOf { it.work })
        }
    }
}
