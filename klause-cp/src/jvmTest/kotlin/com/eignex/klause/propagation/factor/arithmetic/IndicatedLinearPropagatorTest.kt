package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.mark
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.propagation.undoTo
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import org.junit.runner.RunWith
import org.junit.runners.Parameterized
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue
import kotlin.test.fail

@RunWith(Parameterized::class)
class IndicatedLinearPropagatorTest(private val reified: Boolean) {
    @Test
    fun `first root grant pauses unassigned indicated linear rows and resumes to completion`() {
        val n = 4096
        val row = unitRow(n, LinearOp.LE, 2048L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 2L) }, row, numBoolVars = 1))
        state.beginRootFixpoint().forEach { }
        val start = state.work
        state.workLimit = start + 64L

        assertNull(state.advanceRootFixpoint(ExecutionControl.Never))

        assertTrue(state.rootFixpointPending)
        assertTrue(state.work <= state.workLimit)

        var grants = 1
        while (state.rootFixpointPending && grants < 256) {
            state.workLimit = state.work + 64L
            assertNull(state.advanceRootFixpoint(ExecutionControl.Never))
            assertTrue(state.work <= state.workLimit)
            grants++
        }
        assertFalse(state.rootFixpointPending)
        assertTrue(grants > 1)
        assertNull(state.boolValues[0])
    }

    @Test
    fun `short grants pause and resume indicated linear rows when settling the indicator`() {
        val n = 64
        val row = unitRow(n, LinearOp.LE, 32L)
        val state = recordingState(intProblem(Array(n) { IntDomain(1L, 2L) }, row, numBoolVars = 1))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 8L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        factor.assertFinishes(state)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `short grants pause and resume active indicated linear rows during bound tightening`() {
        val n = 64
        val row = unitRow(n, LinearOp.LE, 9L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertEquals(9L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)

        factor.assertFinishes(state)
        assertTrue(state.intDomains.all { it.max == 9L })
    }

    @Test
    fun `undo and indicator change while paused discard the partial indicated row scan`() {
        val n = 16
        val row = unitRow(n, LinearOp.LE, 10L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row, numBoolVars = 1))
        val root = state.mark()
        assertTrue(state.setInt(0, 10L))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 2L
        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        state.undoTo(root)
        state.workLimit = Long.MAX_VALUE
        assertTrue(state.pinBool(0, true))
        assertTrue(state.setInt(1, 4L))
        assertTrue(factor.propagate(state, 0))

        assertEquals(6L, state.intDomains[0].max)
    }

    @Test
    fun `wide indicated linear rows pause within a finite grant and resume to settle`() {
        val n = 64
        val row = wideRow(n, 32L)
        val state = recordingState(intProblem(Array(n) { IntDomain(1L, 2L) }, row, numBoolVars = 1))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 8L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        factor.assertFinishes(state)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `active wide indicated linear rows pause and resume bound tightening across grants`() {
        val n = 16
        val row = wideRow(n, 9L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        // Fund summation, the first tightening, and its wide explanation while leaving later terms pending.
        state.workLimit = state.work + 2L * n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertEquals(9L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)

        factor.assertFinishes(state, attempts = 64)
        assertTrue(state.intDomains.all { it.max == 9L })
    }

    @Test
    fun `short indicated linear row pauses and resumes all bounds settling after fast summation`() {
        val n = 16
        val row = unitRow(n, LinearOp.NE, n.toLong())
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 2L) }, row, numBoolVars = 1), level = 1)
        for (v in 0 until n) assertTrue(state.setInt(v, 1L))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 2L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        factor.assertFinishes(state)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `short indicated linear row pauses and resumes slack skip pass after fast summation`() {
        val n = 16
        val row = unitRow(n, LinearOp.LE, 20L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 2L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        factor.assertFinishes(state, attempts = 8)
        assertTrue(state.intDomains.all { it == IntDomain(0L, 2L) })
    }

    @Test
    fun `short indicated linear row completes while another indicated row is paused`() {
        val longSize = 64
        val shortSize = 4
        val longRow = unitRow(longSize, LinearOp.LE, 32L)
        val shortRow = unitRow(shortSize, LinearOp.LE, 6L, guard = 1, firstVar = longSize)
        val domains = Array(longSize + shortSize) { if (it < longSize) IntDomain(1L, 2L) else IntDomain(0L, 2L) }
        val state = recordingState(intProblem(domains, longRow, shortRow, numBoolVars = 2))
        val longFactor = state.factorAt(0)
        val shortFactor = state.factorAt(1)

        state.workLimit = state.work + 8L
        assertFailsWith<FinitePropagationInterrupted> { longFactor.propagate(state, 0) }
        assertNull(state.boolValues[0])
        val scansBeforeShort = state.compactScanAllocations
        assertTrue(scansBeforeShort > 0L)

        state.workLimit = Long.MAX_VALUE
        assertTrue(shortFactor.propagate(state, 1))
        assertNull(state.boolValues[1])
        assertEquals(scansBeforeShort, state.compactScanAllocations)

        // Resuming the paused row after an intervening non-mutating fire preserves its partial prefix.
        state.workLimit = state.work + (longSize - 8)
        assertTrue(longFactor.propagate(state, 0))
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `fast indicated linear path tightens bounds without allocating a resumable scan`() {
        val row = unitRow(2, LinearOp.LE, 4L)
        val state = recordingState(intProblem(arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)), row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        assertTrue(state.tightenIntMin(0, 2L))
        val factor = state.factorAt(0)

        assertTrue(factor.propagate(state, 0))

        assertEquals(2L, state.intDomains[1].max)
        assertEquals(0L, state.compactScanAllocations)
    }

    private fun unitRow(size: Int, op: LinearOp, rhs: Long, guard: Int = 0, firstVar: Int = 0): Linear {
        val coeffs = LongArray(size) { 1L }
        val vars = IntArray(size) { firstVar + it }
        val activator = Lit.make(guard, true)
        return if (reified) {
            Linear.reified(activator, coeffs, vars, op, rhs)
        } else {
            Linear.implied(activator, coeffs, vars, op, rhs)
        }
    }

    private fun wideRow(size: Int, rhs: Long): Linear {
        val unit = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(4L)
        return Linear.exact(
            refs = IntArray(size) { Term.ofIntVar(it) },
            coefficients = List(size) { unit },
            op = LinearOp.LE,
            rhs = unit * BigFraction.ofLong(rhs),
            reification = if (reified) Linear.Reification.EQUIVALENT else Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
    }

    private fun Propagator.assertFinishes(state: PropagationState, attempts: Int = 32) {
        repeat(attempts) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(propagate(state, 0))
                return
            } catch (_: FinitePropagationInterrupted) {
                // The next grant resumes the paused scan.
            }
        }
        fail("the row did not finish within $attempts grants")
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "reified={0}")
        fun parameters(): List<Array<Any>> = listOf(arrayOf(true), arrayOf(false))
    }
}
