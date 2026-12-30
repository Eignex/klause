package com.eignex.klause.propagation.factor.arithmetic.internals

import com.eignex.klause.factor.table.ConflictTable
import com.eignex.klause.intColumns
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.intdomain.intDomainFromSurvivors
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LinearHelpersHoleReasonsTest {
    @Test
    fun `both scans poll even when no root value was removed`() {
        for (stride in listOf(2L, 3L)) {
            val root = intDomainFromSurvivors(LongArray(257) { it * stride })
            val state = recordingState(intColumns(root))
            var polls = 0
            state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

            assertFailsWith<FinitePropagationInterrupted> { collectHoleAndBoundAntecedents(state, intArrayOf(0)) }
            state.finiteWork.cancellation = ExecutionControl.Never

            assertNull(collectHoleAndBoundAntecedents(state, intArrayOf(0)))
        }
    }

    @Test
    fun `short grants finish both scans with every premise in order`() {
        for (stride in listOf(2L, 3L)) {
            val root = intDomainFromSurvivors(LongArray(257) { it * stride })
            val state = recordingState(intProblem(arrayOf(root, root), numBoolVars = 1))
            val guard = Lit.make(0, true)
            val vars = intArrayOf(0, 1)
            for (v in vars) {
                assertTrue(state.tightenIntMin(v, 8 * stride))
                assertTrue(state.excludeIntValue(v, 12 * stride))
                assertTrue(state.excludeIntValue(v, 240 * stride))
            }
            state.workLimit = state.work + 32
            assertFailsWith<FinitePropagationInterrupted> {
                collectHoleAndBoundAntecedents(state, vars, guard, includeExtraLit = true)
            }

            var reason: IntArray? = null
            for (attempt in 1..24) {
                state.workLimit = state.work + 32
                try {
                    reason = collectHoleAndBoundAntecedents(state, vars.copyOf(), guard, includeExtraLit = true)
                    break
                } catch (_: FinitePropagationInterrupted) {
                    continue
                }
            }

            val expected = intArrayOf(
                guard,
                Lit.make(state.atomVarGe(0, 8 * stride), false),
                Lit.make(state.atomVarEq(0, 12 * stride), true),
                Lit.make(state.atomVarEq(0, 240 * stride), true),
                Lit.make(state.atomVarGe(1, 8 * stride), false),
                Lit.make(state.atomVarEq(1, 12 * stride), true),
                Lit.make(state.atomVarEq(1, 240 * stride), true),
            )
            assertContentEquals(expected, reason)
        }
    }

    @Test
    fun `queued factors finish independent explanations before pruning`() {
        val root = intDomainFromSurvivors(LongArray(129) { it * 2L })
        val first = ConflictTable(intArrayOf(0), longArrayOf(12))
        val second = ConflictTable(intArrayOf(1), longArrayOf(24))
        val state = recordingState(intProblem(arrayOf(root, root), first, second))
        state.beginRootFixpoint().forEach { }
        state.workLimit = state.work + 32
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertTrue(12L in state.intDomains[0])

        repeat(24) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 32
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertFalse(12L in state.intDomains[0])
        assertFalse(24L in state.intDomains[1])
    }

    @Test
    fun `undo replaces the interrupted prefix with the sibling holes`() {
        val root = intDomainFromSurvivors(LongArray(129) { it * 3L })
        val state = recordingState(intColumns(root))
        val mark = state.mark()
        assertTrue(state.excludeIntValue(0, 3))
        state.workLimit = state.work + 16
        assertFailsWith<FinitePropagationInterrupted> { collectHoleAndBoundAntecedents(state, intArrayOf(0)) }

        state.undoTo(mark)
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.excludeIntValue(0, 6))
        val reason = collectHoleAndBoundAntecedents(state, intArrayOf(0))

        assertContentEquals(intArrayOf(Lit.make(state.atomVarEq(0, 6), true)), reason)
    }
}
