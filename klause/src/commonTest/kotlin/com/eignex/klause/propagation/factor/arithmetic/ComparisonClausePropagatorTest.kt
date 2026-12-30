package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.ComparisonClause
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ComparisonClausePropagatorTest {
    @Test
    fun `cancellation inside a false prefix leaves the two open alternatives pending`() {
        val vars = IntArray(514).also {
            it[it.lastIndex - 1] = 1
            it[it.lastIndex] = 2
        }
        val clause = ComparisonClause(vars, Array(vars.size) { LinearOp.LE }, LongArray(vars.size))
        val state = recordingState(intProblem(clause, IntDomain(1, 1), IntDomain(0, 1), IntDomain(0, 1)))
        state.beginRootFixpoint().forEach { }
        var polls = 0

        assertNull(state.advanceRootFixpoint(ExecutionControl { ++polls >= 2 }))

        assertTrue(state.rootFixpointPending)
        repeat(16) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }
        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(0, 1), state.intDomains[1])
        assertEquals(IntDomain(0, 1), state.intDomains[2])
    }

    @Test
    fun `successive grants finish the entire unit reason before tightening`() {
        val vars = IntArray(257).also {
            it[1] = 1
            it[it.lastIndex] = 2
        }
        val clause = ComparisonClause(vars, Array(vars.size) { LinearOp.LE }, LongArray(vars.size))
        val state = recordingState(intProblem(clause, IntDomain(1, 1), IntDomain(0, 1), IntDomain(1, 1)))
        state.beginRootFixpoint().forEach { }
        state.workLimit = state.work + vars.size + 32

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertEquals(IntDomain(0, 1), state.intDomains[1])
        repeat(16) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 64
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }

        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(0, 0), state.intDomains[1])
        val first = Lit.make(state.atomVarGe(0, 1), false)
        val last = Lit.make(state.atomVarGe(2, 1), false)
        val expected = IntArray(vars.size - 1) { if (it == vars.size - 2) last else first }
        assertContentEquals(expected, state.intMaxAntecedents[1])
    }

    @Test
    fun `a parked unit that becomes false contributes to the complete conflict reason`() {
        val vars = intArrayOf(0, 1, 2, 3)
        val clause = ComparisonClause(vars, Array(vars.size) { LinearOp.LE }, LongArray(vars.size))
        val problem = intProblem(clause, IntDomain(1, 1), IntDomain(0, 1), IntDomain(1, 1), IntDomain(1, 1))
        val state = recordingState(problem)
        val factor = state.factorAt(0)
        state.workLimit = state.work + vars.size + 1
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertTrue(state.setInt(1, 1))
        state.workLimit = state.work + 2
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(factor.conflictReason(state, 0))
        state.workLimit = Long.MAX_VALUE

        assertFalse(factor.propagate(state, 0))

        val expected = IntArray(vars.size) { Lit.make(state.atomVarGe(it, 1), false) }
        assertContentEquals(expected, factor.conflictReason(state, 0))
    }

    @Test
    fun `undo discards a paused prefix before a sibling deduction`() {
        val vars = intArrayOf(0, 1, 2)
        val clause = ComparisonClause(vars, Array(vars.size) { LinearOp.LE }, LongArray(vars.size))
        val state = recordingState(intProblem(clause, IntDomain(0, 1), IntDomain(0, 1), IntDomain(1, 1)))
        val factor = state.factorAt(0)
        val root = state.mark()
        assertTrue(state.setInt(0, 1))
        state.workLimit = state.work + 2
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.setInt(1, 1))
        assertTrue(factor.propagate(state, 0))

        assertEquals(IntDomain(0, 0), state.intDomains[0])
    }
}
