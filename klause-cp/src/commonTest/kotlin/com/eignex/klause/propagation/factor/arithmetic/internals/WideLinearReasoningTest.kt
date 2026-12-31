package com.eignex.klause.propagation.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.Linear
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
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.minus
import com.eignex.util.numbers.parseBigInt
import com.eignex.util.numbers.plus
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class WideLinearReasoningTest {
    private val unit = parseBigInt("1208925819614629174706176")

    @Test
    fun `short grants finish a wide upper bound that leaves every domain open`() {
        val vars = IntArray(257) { it }
        val coefficients = Array(vars.size) { unit + bigIntOf(it.toLong()) }
        val bound = coefficients.reduce { sum, c -> sum + c } - BIG_ONE
        val row = Linear(vars, coefficients, LinearOp.LE, bound)
        val state = recordingState(intProblem(Array(vars.size) { IntDomain(0, 1) }, row))
        state.beginRootFixpoint().forEach { }
        state.workLimit = state.work + 32

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertTrue(state.rootFixpointPending)
        repeat(24) {
            if (state.rootFixpointPending) {
                state.workLimit = state.work + 32
                assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            }
        }
        assertFalse(state.rootFixpointPending)
        assertTrue(state.intDomains.all { it == IntDomain(0, 1) })
    }

    @Test
    fun `cancellation during the quotient scan defers the last deduction`() {
        val vars = IntArray(257) { it }
        val coefficients = Array(vars.size) { unit + bigIntOf(it.toLong()) }
        val row = Linear(vars, coefficients, LinearOp.LE, coefficients.last() - BIG_ONE)
        val state = recordingState(intProblem(Array(vars.size) { IntDomain(0, 1) }, row))
        state.beginRootFixpoint().forEach { }
        val stopAfter = state.work + vars.size + 32

        assertNull(state.advanceRootFixpoint(ExecutionControl { state.work >= stopAfter }))

        assertTrue(state.rootFixpointPending)
        assertEquals(IntDomain(0, 1), state.intDomains.last())
        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
        assertFalse(state.rootFixpointPending)
        assertEquals(IntDomain(0, 0), state.intDomains.last())
    }

    @Test
    fun `a paused bound waits for its complete reason`() {
        val vars = IntArray(97) { it }
        val coefficients = Array(vars.size) { unit + bigIntOf(it.toLong()) }
        val bound = coefficients.first() + coefficients.last() - BIG_ONE
        val row = Linear(vars, coefficients, LinearOp.LE, bound)
        val state = recordingState(intProblem(Array(vars.size) { IntDomain(0, 1) }, row), level = 1)
        assertTrue(state.setInt(0, 1))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2 * vars.size + 16

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        assertEquals(IntDomain(0, 1), state.intDomains.last())
        state.workLimit = state.work + vars.size
        assertTrue(factor.propagate(state, 0))
        assertEquals(IntDomain(0, 0), state.intDomains.last())
        assertContentEquals(intArrayOf(Lit.make(state.atomVarGe(0, 1), false)), state.intMaxAntecedents.last())
    }

    @Test
    fun `undo discards the paused activity before a sibling assignment`() {
        val row = Linear(intArrayOf(0, 1, 2), arrayOf(unit, unit + BIG_ONE, unit), LinearOp.LE, unit + BIG_ONE)
        val state = recordingState(intProblem(Array(3) { IntDomain(0, 1) }, row))
        val root = state.mark()
        assertTrue(state.setInt(0, 1))
        state.currentFactor = 0
        state.workLimit = state.work + 1
        val factor = state.factorAt(0)
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.setInt(1, 1))
        state.currentFactor = 0
        assertTrue(factor.propagate(state, 0))

        assertEquals(IntDomain(0, 0), state.intDomains[0])
    }
}
