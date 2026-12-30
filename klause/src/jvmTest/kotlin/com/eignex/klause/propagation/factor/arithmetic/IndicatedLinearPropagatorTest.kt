package com.eignex.klause.propagation.factor.arithmetic

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.eignex.klause.propagation.FinitePropagationInterrupted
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

@RunWith(Parameterized::class)
class IndicatedLinearPropagatorTest(private val reified: Boolean) {
    @Test
    fun `first root grant pauses unassigned indicated linear rows and resumes to completion`() {
        val n = 4096
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 2048L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 2048L)
        }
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
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 32L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 32L)
        }
        val state = recordingState(intProblem(Array(n) { IntDomain(1L, 2L) }, row, numBoolVars = 1))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 8L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        var finished = false
        for (attempt in 1..32) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `short grants pause and resume active indicated linear rows during bound tightening`() {
        val n = 64
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 9L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 9L)
        }
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertEquals(9L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)

        var finished = false
        for (attempt in 1..32) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertTrue(state.intDomains.all { it.max == 9L })
    }

    @Test
    fun `undo and indicator change while paused discard the partial indicated row scan`() {
        val n = 16
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 10L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 10L)
        }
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
        val unit = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(4L)
        val row = Linear.exact(
            refs = IntArray(n) { Term.ofIntVar(it) },
            coefficients = List(n) { unit },
            op = LinearOp.LE,
            rhs = unit * BigFraction.ofLong(32L),
            reification = if (reified) Linear.Reification.EQUIVALENT else Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val state = recordingState(intProblem(Array(n) { IntDomain(1L, 2L) }, row, numBoolVars = 1))
        val factor = state.factorAt(0)
        state.workLimit = state.work + 8L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        var finished = false
        for (attempt in 1..32) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `active wide indicated linear rows pause and resume bound tightening across grants`() {
        val n = 16
        val unit = BigFraction.ofLong(Long.MAX_VALUE) * BigFraction.ofLong(4L)
        val row = Linear.exact(
            refs = IntArray(n) { Term.ofIntVar(it) },
            coefficients = List(n) { unit },
            op = LinearOp.LE,
            rhs = unit * BigFraction.ofLong(9L),
            reification = if (reified) Linear.Reification.EQUIVALENT else Linear.Reification.IMPLIED,
            activatorLit = Lit.make(0, true),
        )
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        // Fund summation, the first tightening, and its wide explanation while leaving later terms pending.
        state.workLimit = state.work + 2L * n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertEquals(9L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)

        var finished = false
        for (attempt in 1..64) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertTrue(state.intDomains.all { it.max == 9L })
    }

    @Test
    fun `short indicated linear row pauses and resumes all bounds settling after fast summation`() {
        val n = 16
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.NE, n.toLong())
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.NE, n.toLong())
        }
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 2L) }, row, numBoolVars = 1), level = 1)
        for (v in 0 until n) assertTrue(state.setInt(v, 1L))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 2L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertNull(state.boolValues[0])

        var finished = false
        for (attempt in 1..32) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertEquals(false, state.boolValues[0])
    }

    @Test
    fun `short indicated linear row pauses and resumes slack skip pass after fast summation`() {
        val n = 16
        val guard = Lit.make(0, true)
        val coeffs = LongArray(n) { 1L }
        val vars = IntArray(n) { it }
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 20L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 20L)
        }
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 2L) }, row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }

        var finished = false
        for (attempt in 1..8) {
            state.workLimit = state.work + 8L
            try {
                assertTrue(factor.propagate(state, 0))
                finished = true
                break
            } catch (_: FinitePropagationInterrupted) {
                continue
            }
        }
        assertTrue(finished)
        assertTrue(state.intDomains.all { it == IntDomain(0L, 2L) })
    }

    @Test
    fun `short indicated linear row completes while another indicated row is paused`() {
        val longSize = 64
        val shortSize = 4
        val longGuard = Lit.make(0, true)
        val shortGuard = Lit.make(1, true)
        val longRow = if (reified) {
            Linear.reified(longGuard, LongArray(longSize) { 1L }, IntArray(longSize) { it }, LinearOp.LE, 32L)
        } else {
            Linear.implied(longGuard, LongArray(longSize) { 1L }, IntArray(longSize) { it }, LinearOp.LE, 32L)
        }
        val shortCoeffs = LongArray(shortSize) { 1L }
        val shortVars = IntArray(shortSize) { longSize + it }
        val shortRow = if (reified) {
            Linear.reified(shortGuard, shortCoeffs, shortVars, LinearOp.LE, 6L)
        } else {
            Linear.implied(shortGuard, shortCoeffs, shortVars, LinearOp.LE, 6L)
        }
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
        val guard = Lit.make(0, true)
        val coeffs = longArrayOf(1L, 1L)
        val vars = intArrayOf(0, 1)
        val row = if (reified) {
            Linear.reified(guard, coeffs, vars, LinearOp.LE, 4L)
        } else {
            Linear.implied(guard, coeffs, vars, LinearOp.LE, 4L)
        }
        val state = recordingState(intProblem(arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)), row, numBoolVars = 1))
        assertTrue(state.pinBool(0, true))
        assertTrue(state.tightenIntMin(0, 2L))
        val factor = state.factorAt(0)

        assertTrue(factor.propagate(state, 0))

        assertEquals(2L, state.intDomains[1].max)
        assertEquals(0L, state.compactScanAllocations)
    }

    companion object {
        @JvmStatic
        @Parameterized.Parameters(name = "reified={0}")
        fun parameters(): List<Array<Any>> = listOf(arrayOf(true), arrayOf(false))
    }
}
