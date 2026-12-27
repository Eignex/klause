package com.eignex.klause.presolve.structural

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceFormat
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveMatrixCodec
import com.eignex.klause.presolve.tolerantSemantics
import com.eignex.klause.stats.PresolveInvocationOutcome
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertTrue

class SubsetDominationTest {
    // Repeated sweeps of one matrix, which carry completed comparisons from each sweep to the next.
    private class Sweeps(
        problem: Problem,
        private val state: SubsetDomination = SubsetDomination(),
        allowance: Long = Long.MAX_VALUE,
    ) {
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))
        val budget = PresolveBudget(allowance)
        private val cursor = matrix.newCursor()
        private val token = budget.orSpent(ExecutionControl.Never)

        fun removeDominated(slice: Long = Long.MAX_VALUE): Boolean {
            val control = if (slice == Long.MAX_VALUE) token else budget.slice(slice)
            return state.removeDominatedOnMatrix(matrix, cursor, control)
        }
    }

    @Test
    fun `indexed subsets should remain productive above the old row cap`() {
        val count = 1_600
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, count + 2, Array(count + 2) { IntDomain(0, 1) },
            listOf(small, large) + List(count) { Linear(intArrayOf(1), intArrayOf(it + 2), LinearOp.LE, 0) })
        val sweeps = Sweeps(problem)

        val dropped = sweeps.removeDominated()

        val call = sweeps.budget.invocations.single()
        assertTrue(dropped)
        assertFalse(sweeps.matrix.isLive(1))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(sweeps.matrix))
        assertEquals(problem.factors.filter { it !== large }, reduced.factors.toList())
        assertEquals(PresolveInvocationOutcome.CHANGED, call.outcome)
        assertEquals(1, call.input.factors - call.output.factors)
        assertTrue(call.work < count * 120L)
        assertEquals(sweeps.budget.spent(), call.work)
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
        val sweeps = Sweeps(problem)

        val first = sweeps.removeDominated()
        sweeps.matrix.addRow(PresolveMatrixCodec.rowFromLinear(extra), origin = extra, foldSingleVar = false)
        val second = sweeps.removeDominated()

        assertFalse(first)
        assertFalse(second)
        assertEquals(3, sweeps.matrix.liveSlotCount)
        assertEquals(listOf(PresolveInvocationOutcome.COMPLETE_MISS, PresolveInvocationOutcome.ELIGIBILITY_SKIP),
            sweeps.budget.invocations.map { it.outcome })
        assertEquals(sweeps.budget.spent(), sweeps.budget.invocations.sumOf { it.work })
    }

    @Test
    fun `changed bounds rows and dominators should invalidate completed misses`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 0)
        val source = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large))
        for (index in 0..2) {
            val sweeps = Sweeps(source)
            assertFalse(sweeps.removeDominated())

            when (index) {
                0 -> sweeps.matrix.tightenIntUpper(1, 0L)
                1 -> sweeps.matrix.replaceRow(
                    1,
                    PresolveMatrixCodec.rowFromLinear(Linear(intArrayOf(1, 1), intArrayOf(0, 1), LinearOp.LE, 1)),
                    foldSingleVar = false,
                )
                else -> sweeps.matrix.replaceRow(
                    0,
                    PresolveMatrixCodec.rowFromLinear(Linear(intArrayOf(1), intArrayOf(1), LinearOp.LE, 0)),
                    foldSingleVar = false,
                )
            }

            val dropped = sweeps.removeDominated()

            assertEquals(index != 2, dropped)
            assertEquals(if (index == 2) 2 else 1, sweeps.matrix.liveSlotCount)
            assertEquals(if (index == 2) PresolveInvocationOutcome.COMPLETE_MISS else PresolveInvocationOutcome.CHANGED,
                sweeps.budget.invocations.last().outcome)
        }
    }

    @Test
    fun `a new related dominator should not repeat a completed pair`() {
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 1)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val tighter = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large))
        val changed = Problem(0, 2, Array(2) { IntDomain(0, 1) }, listOf(small, large, tighter))

        val cold = Sweeps(changed)
        assertTrue(cold.removeDominated())
        val coldWork = cold.budget.invocations.single().work

        val sweeps = Sweeps(problem)
        assertFalse(sweeps.removeDominated())

        sweeps.matrix.addRow(PresolveMatrixCodec.rowFromLinear(tighter), origin = tighter, foldSingleVar = false)
        val dropped = sweeps.removeDominated()

        assertTrue(dropped)
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(sweeps.matrix))
        assertEquals(listOf(small, tighter), reduced.factors.toList())
        assertEquals(PresolveInvocationOutcome.CHANGED, sweeps.budget.invocations.last().outcome)
        assertTrue(sweeps.budget.invocations.last().work < coldWork)
    }

    @Test
    fun `rows wider than 128 terms should be dropped when funded`() {
        val width = 135
        val small = Linear(IntArray(width - 1) { 1 }, IntArray(width - 1) { it }, LinearOp.LE, 10)
        val large = Linear(IntArray(width) { 1 }, IntArray(width) { it }, LinearOp.LE, 11)
        val problem = Problem(0, width, Array(width) { IntDomain(0, 1) }, listOf(small, large))
        val sweeps = Sweeps(problem)

        assertTrue(sweeps.removeDominated())
        assertFalse(sweeps.matrix.isLive(1))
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
        val sweeps = Sweeps(problem)

        assertFalse(sweeps.removeDominated(slice = 600_000L))
        assertFalse(sweeps.removeDominated(slice = Long.MAX_VALUE))
        assertFalse(sweeps.removeDominated(slice = Long.MAX_VALUE))

        val calls = sweeps.budget.invocations
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.COMPLETE_MISS,
            PresolveInvocationOutcome.ELIGIBILITY_SKIP), calls.map { it.outcome })
        assertTrue(calls[1].work < calls[0].work)
        assertTrue(calls[2].work < calls[1].work)
        assertEquals(sweeps.budget.spent(), calls.sumOf { it.work })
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
        val sweeps = Sweeps(source)
        assertFalse(sweeps.removeDominated())

        sweeps.matrix.tombstone(rows.size)
        val dropped = sweeps.removeDominated()

        assertFalse(dropped)
        assertEquals(rows.size, sweeps.matrix.liveSlotCount)
        assertEquals(PresolveInvocationOutcome.ELIGIBILITY_SKIP, sweeps.budget.invocations.last().outcome)
        assertTrue(sweeps.budget.invocations.last().work < 35_000L)
    }

    @Test
    fun `bounded calls should resume row normalization until the comparison drops its target`() {
        val count = 14
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val large = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.LE, 1)
        val problem = Problem(0, count + 2, Array(count + 2) { IntDomain(0, 1) },
            listOf(small, large) + List(count) { Linear(intArrayOf(1), intArrayOf(it + 2), LinearOp.LE, 0) })
        val sweeps = Sweeps(problem)

        val first = sweeps.removeDominated(slice = 900L)
        val second = sweeps.removeDominated(slice = Long.MAX_VALUE)

        val calls = sweeps.budget.invocations
        assertFalse(first)
        assertTrue(second)
        assertFalse(sweeps.matrix.isLive(1))
        val reduced = assertNotNull(PresolveMatrixCodec.materialize(sweeps.matrix))
        assertEquals(problem.factors.filter { it !== large }, reduced.factors.toList())
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.CHANGED),
            calls.map { it.outcome })
        assertTrue(calls[1].work < calls[0].work)
        assertEquals(sweeps.budget.spent(), calls.sumOf { it.work })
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
        val sweeps = Sweeps(source)
        assertFalse(sweeps.removeDominated(slice = 900L))

        sweeps.matrix.replaceRow(0, PresolveMatrixCodec.rowFromLinear(loose), origin = loose, foldSingleVar = false)
        val dropped = sweeps.removeDominated(slice = Long.MAX_VALUE)

        assertFalse(dropped)
        assertEquals(count + 2, sweeps.matrix.liveSlotCount)
        assertEquals(listOf(PresolveInvocationOutcome.INTERRUPTED, PresolveInvocationOutcome.COMPLETE_MISS),
            sweeps.budget.invocations.map { it.outcome })
    }

    @Test
    fun `cancellation should retain completed drops and report interruption`() {
        val count = 200
        val small = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val problem = Problem(0, count + 1, Array(count + 1) { IntDomain(0, 1) },
            listOf(small) + List(count) { Linear(intArrayOf(1, 1), intArrayOf(0, it + 1), LinearOp.LE, 1) })
        val sweeps = Sweeps(problem, allowance = 35_000L)

        val dropped = sweeps.removeDominated()

        val call = sweeps.budget.invocations.single()
        assertTrue(dropped)
        assertTrue(sweeps.matrix.isLive(0))
        assertEquals(PresolveInvocationOutcome.INTERRUPTED, call.outcome)
        assertTrue(call.input.factors - call.output.factors in 1 until count)
        assertEquals(sweeps.budget.spent(), call.work)
    }

    @Test
    fun `equilibrated large-coefficient rows should not dominate tighter scaled rows under numerical tolerance`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 1_000_000L)
        val scale = 100_000_000_000_000L
        val small = Linear(longArrayOf(scale, 1L), intArrayOf(0, 1), LinearOp.LE, 0L)
        val large = Linear(longArrayOf(3L * scale, 3L, 1L), intArrayOf(0, 1, 2), LinearOp.LE, 0L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(-10, 10), IntDomain(-10, 10), IntDomain(-1, 0)),
            factors = listOf(small, large),
            semantics = mps,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), ExecutionControl.Never,
        )

        assertFalse(dropped)
        assertEquals(2, matrix.liveSlotCount)
    }

    @Test
    fun `positive relative tolerance should prevent subset domination`() {
        val mps = tolerantSemantics(SourceFormat.MPS, relative = 1_000_000L)
        val small = Linear(longArrayOf(1L), intArrayOf(0), LinearOp.LE, -1_000_000_000L)
        val large = Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 0L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 2,
            intDomains = arrayOf(IntDomain(-2_000_000_000L, 0L), IntDomain(0L, 1_000_000_000L)),
            factors = listOf(small, large),
            semantics = mps,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), ExecutionControl.Never,
        )

        assertFalse(dropped)
        assertEquals(2, matrix.liveSlotCount)
    }

    @Test
    fun `small-coefficient exact-tolerance rows should still dominate wider rows under numerical tolerance`() {
        val mps = tolerantSemantics(SourceFormat.MPS, absolute = 10_000_000L)
        val scale = 100_000_000_000_000L
        val small = Linear(longArrayOf(1L, 1L), intArrayOf(0, 1), LinearOp.LE, 0L)
        val large = Linear(longArrayOf(3L * scale, 3L * scale, 1L), intArrayOf(0, 1, 2), LinearOp.LE, 0L)
        val problem = Problem(
            numBoolVars = 0,
            numIntVars = 3,
            intDomains = arrayOf(IntDomain(-10, 10), IntDomain(-10, 10), IntDomain(-1, 0)),
            factors = listOf(small, large),
            semantics = mps,
        )
        val matrix = assertNotNull(PresolveMatrixCodec.load(problem, foldSingleVar = false))

        val dropped = SubsetDomination().removeDominatedOnMatrix(
            matrix, matrix.newCursor(), ExecutionControl.Never,
        )

        assertTrue(dropped)
        assertEquals(1, matrix.liveSlotCount)
        assertTrue(matrix.isLive(0))
        assertFalse(matrix.isLive(1))
    }

    @Test
    fun `many disjoint narrow and wide rows on a shared anchor should skip tested dominators on recheck`() {
        val n = 400
        val numVars = 1 + 3 * n
        val narrow = List(n) { i -> Linear(intArrayOf(1, 1), intArrayOf(0, 1 + i), LinearOp.LE, 1) }
        val wide = List(n) { j ->
            Linear(intArrayOf(1, 1, 1), intArrayOf(0, 1 + n + 2 * j, 2 + n + 2 * j), LinearOp.LE, 2)
        }
        val tighter = Linear(intArrayOf(1), intArrayOf(0), LinearOp.LE, 0)
        val domains = Array(numVars) { IntDomain(0, 1) }
        val base = Problem(0, numVars, domains, narrow + wide)
        val withTighter = Problem(0, numVars, domains, narrow + wide + tighter)

        val cold = Sweeps(withTighter)
        assertTrue(cold.removeDominated())
        val coldWork = cold.budget.invocations.single().work

        val sweeps = Sweeps(base)
        assertFalse(sweeps.removeDominated())
        assertEquals(2 * n, sweeps.matrix.liveSlotCount)

        sweeps.matrix.addRow(PresolveMatrixCodec.rowFromLinear(tighter), origin = tighter, foldSingleVar = false)
        assertTrue(sweeps.removeDominated())
        assertEquals(n + 1, sweeps.matrix.liveSlotCount)
        assertTrue(sweeps.budget.invocations.last().work < coldWork)
    }
}
