package com.eignex.klause.propagation.factor.table

import com.eignex.klause.factor.table.Table
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.intdomain.SurvivorsDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.completePendingFiniteMutation
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.rootPropagatedState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.resources.SliceBudget
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class TablePropagatorSupportSweepTest {
    private val wildcardXs = intArrayOf(0, 1, 2, 3, 4, 5)
    private val earlyWildcardLo = longArrayOf(
        0, 0, 0, 0, 0, 0,
        0, 1, 1, 0, 0, 0,
        0, 1, 0, 1, 0, 0,
        0, 1, 0, 0, 1, 0,
        0, 1, 0, 0, 0, 1,
        1, 0, 0, 0, 0, 0,
    )
    private val earlyWildcardHi = longArrayOf(
        0, 0, 0, 0, 0, 0,
        0, 1, 1, 1, 1, 1,
        0, 1, 1, 1, 1, 1,
        0, 1, 1, 1, 1, 1,
        0, 1, 1, 1, 1, 1,
        1, 0, 1, 1, 1, 1,
    )

    @Test
    fun `early full support retires columns while preserving nominal sweep work for ground and interval tables`() {
        val arity = 10
        val survivingRows = 256
        val rows = survivingRows + 1
        val xs = IntArray(arity) { it }
        fun tuplesWithSupportRow(supportRow: Int) = LongArray(rows * arity) { cell ->
            val r = cell / arity
            if (cell % arity == 0) if (r == survivingRows) 1L else 0L
            else if (r == supportRow) 1L else 0L
        }
        val earlyTuples = tuplesWithSupportRow(1)
        val lateTuples = tuplesWithSupportRow(survivingRows - 1)

        for (interval in listOf(false, true)) {
            fun runSweep(tuples: LongArray): Triple<PropagationState, Long, Long> {
                val table = Table(xs, tuples, hi = if (interval) tuples else null)
                val state = rootPropagatedState(intProblem(table, *Array(arity) { IntDomain(0, 1) }))
                state.currentLevel = 1
                check(state.tightenIntMax(0, 0L))
                val before = state.work
                assertNull(state.runToFixpoint(allFactors = false))
                val visits = requireNotNull(state.tableBitsetScratch).lastSweepSupportVisits
                return Triple(state, state.work - before, visits)
            }
            val (earlyState, earlyWork, earlyVisits) = runSweep(earlyTuples)
            val (lateState, lateWork, lateVisits) = runSweep(lateTuples)

            assertTrue(earlyVisits < lateVisits)
            assertEquals(lateWork, earlyWork)
            for (col in 1 until arity) {
                assertEquals(IntDomain(0, 1), earlyState.intDomains[col])
                assertEquals(IntDomain(0, 1), lateState.intDomains[col])
            }
        }
    }

    @Test
    fun `wildcard retirement and changed column filtering preserve slice budget boundaries`() {
        val lateLo = longArrayOf(
            0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0,
            0, 1, 1, 0, 0, 0,
            0, 1, 0, 1, 0, 0,
            1, 0, 0, 0, 0, 0,
        )
        val lateHi = longArrayOf(
            0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0,
            0, 1, 1, 1, 1, 1,
            0, 1, 1, 1, 1, 1,
            1, 0, 1, 1, 1, 1,
        )
        val early = rootPropagatedState(
            intProblem(Table(wildcardXs, earlyWildcardLo, hi = earlyWildcardHi), *Array(6) { IntDomain(0, 1) }),
        )
        val late = rootPropagatedState(
            intProblem(Table(wildcardXs, lateLo, hi = lateHi), *Array(6) { IntDomain(0, 1) }),
        )
        assertEquals(late.work, early.work)

        fun exhaustBudget(state: PropagationState): Int {
            val root = state.mark()
            val budget = SliceBudget({ 0L }, { 0L }, { state.work }).apply { begin(Long.MAX_VALUE, sliceNodes = 1L) }
            var steps = 0
            while (!budget.expired() && steps < 200) {
                state.currentLevel = 1
                check(state.tightenIntMax(0, 0L))
                assertNull(state.runToFixpoint(allFactors = false))
                state.undoTo(root)
                steps++
            }
            assertTrue(budget.expired())
            return steps
        }
        val earlySteps = exhaustBudget(early)
        val lateSteps = exhaustBudget(late)

        assertTrue(earlySteps > 1)
        assertEquals(lateSteps, earlySteps)
        assertEquals(late.work, early.work)
        assertTrue(
            requireNotNull(early.tableBitsetScratch).lastSweepSupportVisits <
                requireNotNull(late.tableBitsetScratch).lastSweepSupportVisits,
        )
    }

    @Test
    fun `single unit grants finish bitset sweep when skipped column work exceeds grant size`() {
        val problem = intProblem(
            Table(wildcardXs, earlyWildcardLo, hi = earlyWildcardHi), *Array(6) { IntDomain(0, 1) },
        )
        val direct = rootPropagatedState(problem, resumable = true)
        direct.levelToDecisionVar.add(0)
        direct.currentLevel = 1
        check(direct.tightenIntMax(0, 0L))
        assertNull(direct.runToFixpoint(allFactors = false))

        val resumable = rootPropagatedState(problem, resumable = true)
        resumable.levelToDecisionVar.add(0)
        resumable.currentLevel = 1
        check(resumable.tightenIntMax(0, 0L))
        resumable.beginSeedFixpoint().forEach { }
        resumable.currentFactor = 0
        val factor = resumable.factorAt(0)
        var finished = false
        var steps = 0
        while (!finished && steps < 4_000) {
            steps++
            resumable.workLimit = resumable.work + 1
            try {
                assertTrue(factor.propagate(resumable, 0))
                finished = true
            } catch (_: FinitePropagationInterrupted) {
                resumable.workLimit = Long.MAX_VALUE
                if (resumable.pendingFiniteMutation != null) resumable.completePendingFiniteMutation()
            }
        }

        assertTrue(finished && steps > 1)
        for (col in wildcardXs.indices) assertEquals(direct.intDomains[col], resumable.intDomains[col])
    }

    @Test
    fun `column retirement still filters trailing dead rows and restores them after undo`() {
        val tuples = longArrayOf(0, 0, 0, 0, 1, 1, 1, 0, 2, 1, 1, 3)
        for (interval in listOf(false, true)) {
            val state = rootPropagatedState(
                intProblem(
                    Table(intArrayOf(0, 1, 2), tuples, hi = if (interval) tuples else null),
                    IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3),
                ),
            )
            val root = state.mark()

            state.currentLevel = 1
            check(state.tightenIntMax(0, 0L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(0, 1), state.intDomains[1])
            assertEquals(IntDomain(0, 1), state.intDomains[2])

            val level1 = state.mark()
            state.currentLevel = 2
            check(state.tightenIntMin(1, 1L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(1, 1), state.intDomains[2])

            state.undoTo(level1)
            state.currentLevel = 2
            assertFalse(state.tightenIntMin(2, 2L))

            state.undoTo(root)
            state.currentLevel = 1
            check(state.tightenIntMin(0, 1L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(0, 1), state.intDomains[1])
            assertEquals(IntDomain(2, 3), state.intDomains[2])

            state.currentLevel = 2
            check(state.tightenIntMax(1, 0L))
            assertNull(state.runToFixpoint(allFactors = false))
            assertEquals(IntDomain(2, 2), state.intDomains[2])
        }
    }

    @Test
    fun `interval column retirement across word boundaries and sparse domains preserves exact pruning`() {
        val sparse = SurvivorsDomain(0, 130, longArrayOf(0, 63, 64, 130))
        val lo = longArrayOf(0, -5, 0, 0, 0, 1, 0, 64, 64, 2, 0, 1, 30, 130, 0)
        val hi = longArrayOf(0, 200, 63, 63, 0, 1, 1, 130, 64, 2, 0, 1, 90, 130, 0)
        val state = PropagationState(
            intProblem(
                Table(intArrayOf(0, 1, 2, 3, 4), lo, hi = hi),
                IntDomain(0, 2), IntDomain(0, 5), IntDomain(0, 130), sparse, IntDomain(0, 2),
            ),
            Assumptions.None,
        )

        assertNull(state.runToFixpoint(allFactors = true))

        assertEquals(IntDomain(0, 1), state.intDomains[0])
        assertEquals(IntDomain(0, 5), state.intDomains[1])
        assertEquals(IntDomain(0, 130), state.intDomains[2])
        assertEquals(sparse, state.intDomains[3])
        assertEquals(IntDomain(0, 2).excludeValue(1L), state.intDomains[4])
    }

    @Test
    fun `short grants finish bitset sweep and pruning after out of order column retirement`() {
        val arity = 5
        val lo = LongArray(160 * arity) { cell ->
            val r = cell / arity
            when (cell % arity) {
                0 -> (r % 3).toLong()
                1, 3 -> (r % 2).toLong()
                2 -> if (r == 0) 0L else 1L
                else -> (r % 2 * 2).toLong()
            }
        }
        val domains = arrayOf(IntDomain(0, 3), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 3))
        for (interval in listOf(false, true)) {
            val table = Table(IntArray(arity) { it }, lo, hi = if (interval) lo else null)
            val reference = PropagationState(intProblem(table, *domains), Assumptions.None)
            assertNull(reference.runToFixpoint(allFactors = true))

            val state = PropagationState(intProblem(table, *domains), Assumptions.None)
            state.beginRootFixpoint().forEach { }
            repeat(512) {
                if (state.rootFixpointPending) {
                    state.workLimit = state.work + 24
                    assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
                }
            }

            assertFalse(state.rootFixpointPending)
            for (col in 0 until arity) assertEquals(reference.intDomains[col], state.intDomains[col])
        }
    }

    @Test
    fun `short warm grants resume after undo and changed column feasibility detects conflict`() {
        val lo = LongArray(64 * 3) { cell ->
            val r = cell / 3
            when (cell % 3) {
                0 -> (r % 2).toLong()
                1 -> (r / 32).toLong()
                else -> if (r < 32) (r % 2).toLong() else 2L
            }
        }
        val state = rootPropagatedState(
            intProblem(Table(intArrayOf(0, 1, 2), lo, hi = lo), IntDomain(0, 1), IntDomain(0, 1), IntDomain(0, 2)),
            resumable = true,
        )
        val root = state.mark()

        state.levelToDecisionVar.add(1)
        state.currentLevel = 1
        check(state.tightenIntMax(1, 0L))
        state.beginSeedFixpoint().forEach { }
        var steps = 0
        while (state.rootFixpointPending && steps < 4_000) {
            steps++
            state.workLimit = state.work + 8
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        }
        assertFalse(state.rootFixpointPending)
        assertTrue(steps > 10)
        assertEquals(IntDomain(0, 1), state.intDomains[2])

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        state.currentLevel = 1
        check(state.tightenIntMin(1, 1L))
        check(state.tightenIntMax(2, 1L))
        assertNotNull(state.runToFixpoint(allFactors = false))
    }
}
