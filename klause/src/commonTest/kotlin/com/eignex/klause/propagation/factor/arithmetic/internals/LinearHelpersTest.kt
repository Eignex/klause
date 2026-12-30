package com.eignex.klause.propagation.factor.arithmetic.internals

import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.propagation.PropagationState
import com.eignex.klause.propagation.factorAt
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.solution.Assumptions
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LinearHelpersTest {
    @Test
    fun `pinning the other term should exclude a value despite a wide endpoint`() {
        val row = Linear(intArrayOf(2, 1), intArrayOf(0, 1), LinearOp.NE, 4)
        val session = PropagationSession(intProblem(row, IntDomain(0, Long.MAX_VALUE), IntDomain(0, 1)))

        session.pinInt(1, 0)

        assertFalse(2L in session.intDomain(0))
        assertTrue(1L in session.intDomain(0) && 3L in session.intDomain(0))
    }

    @Test
    fun `a wide residual should exclude its integral quotient`() {
        val domain = IntDomain(0, Long.MAX_VALUE)
        val fixed = IntDomain(Long.MAX_VALUE, Long.MAX_VALUE)
        val state = PropagationState(Problem(0, 2, arrayOf(domain, fixed), emptyArray()), Assumptions.None)

        assertTrue(propagateLinearBounds(state, longArrayOf(2, -1), intArrayOf(0, 1), LinearOp.NE, 1))

        assertFalse((1L shl 62) in state.intDomains[0])
    }

    @Test
    fun `a wide fixed sum should exclude a value even when both row endpoints fit`() {
        val domains = arrayOf(IntDomain(-2, -1), IntDomain(Long.MAX_VALUE, Long.MAX_VALUE), IntDomain(1, 1))
        val state = PropagationState(Problem(0, 3, domains, emptyArray()), Assumptions.None)

        assertTrue(propagateLinearBounds(state, longArrayOf(1, 1, 1), intArrayOf(0, 1, 2), LinearOp.NE, Long.MAX_VALUE))

        assertFalse(-1L in state.intDomains[0])
    }

    @Test
    fun `successive reasons should deduplicate holes and keep their own ordered premises`() {
        val problem = Problem(1, 2, Array(2) { IntDomain(0, 5) }, emptyArray())
        val state = PropagationState(problem, Assumptions.None)
        assertTrue(state.excludeIntValue(0, 2))
        assertTrue(state.tightenIntMin(1, 1))
        val guard = Lit.make(0, true)
        val first = collectHoleAndBoundAntecedents(state, intArrayOf(0, 0, 1), guard, includeExtraLit = true)

        val second = collectHoleAndBoundAntecedents(state, intArrayOf(1, 0))

        val hole = Lit.make(state.atomVarEq(0, 2), true)
        val lower = Lit.make(state.atomVarGe(1, 1), false)
        assertContentEquals(intArrayOf(guard, hole, lower), first)
        assertContentEquals(intArrayOf(lower, hole), second)
    }

    @Test
    fun `fast compact linear interval tightens both bounds under an unlimited grant`() {
        val state = PropagationState(
            Problem(0, 2, arrayOf(IntDomain(0L, 5L), IntDomain(0L, 5L)), emptyArray()),
            Assumptions.None,
        )

        assertTrue(
            propagateLinearInterval(
                state,
                coeffs = longArrayOf(1L, 1L),
                vars = intArrayOf(0, 1),
                lower = 7L,
                upper = 8L,
                hasLower = true,
                hasUpper = true,
            ),
        )

        assertEquals(IntDomain(2L, 5L), state.intDomains[0])
        assertEquals(IntDomain(2L, 5L), state.intDomains[1])
        assertEquals(0L, state.compactScanAllocations)
    }

    @Test
    fun `compact linear row pauses mid tightening after fast summation and resumes to completion`() {
        val n = 16
        val row = Linear(LongArray(n) { 1L }, IntArray(n) { it }, LinearOp.LE, 5L)
        val state = recordingState(intProblem(Array(n) { IntDomain(0L, 10L) }, row))
        state.currentFactor = 0
        val factor = state.factorAt(0)
        state.workLimit = state.work + n + 4L

        assertFailsWith<FinitePropagationInterrupted> { factor.propagate(state, 0) }
        assertEquals(5L, state.intDomains.first().max)
        assertEquals(10L, state.intDomains.last().max)
        assertTrue(state.compactScanAllocations > 0L)

        var finished = false
        for (attempt in 1..16) {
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
        assertTrue(state.intDomains.all { it.max == 5L })
    }
}
