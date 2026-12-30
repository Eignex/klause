package com.eignex.klause.propagation.factor.circuit.internals

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.propagation.FinitePropagationInterrupted
import com.eignex.klause.propagation.recordingState
import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

class CandidateArcsTest {

    @Test
    fun `more than two billion non-self arcs should preserve reverse reachability`() {
        val n = 46_342
        val domains = arrayOf(IntDomain(0, n - 1L), IntDomain(1, n - 1L), IntDomain(0, n - 2L))
        val state = recordingState(intProblem(domains))
        val succ = IntArray(n)
        succ[0] = 1
        succ[n - 1] = 2
        val arcs = CandidateArcs(succ)

        arcs.indexReversed(state)

        assertTrue(arcs.reached(state, root = 0, forward = false).all { it })
    }

    @Test
    fun `an oversized reverse index should distinguish indirect predecessors from isolated nodes`() {
        val n = 70_000
        val domains = arrayOf(IntDomain(1, 31_000), IntDomain(0, 0), IntDomain(n - 1L, n - 1L))
        val state = recordingState(intProblem(domains))
        val succ = IntArray(n)
        succ[1] = 1
        succ[n - 1] = 2
        val arcs = CandidateArcs(succ)

        arcs.indexReversed(state)

        assertContentEquals(BooleanArray(n) { it != n - 1 }, arcs.reached(state, root = 0, forward = false))
    }

    @Test
    fun `reverse construction should stop within a pass and rebuild from the same domains`() {
        val n = 256
        val state = recordingState(intProblem(arrayOf(IntDomain(0, 63))))
        val arcs = CandidateArcs(IntArray(n))
        for (stop in listOf(16, 300)) {
            var polls = 0
            state.finiteWork.cancellation = ExecutionControl { ++polls >= stop }

            assertFailsWith<FinitePropagationInterrupted> { arcs.indexReversed(state) }
            state.finiteWork.cancellation = ExecutionControl.Never

            arcs.indexReversed(state)
            assertTrue(arcs.reached(state, root = 0, forward = false).all { it })
        }
    }

    @Test
    fun `interrupted walks should restart with an empty frontier`() {
        val n = 256
        for (upper in listOf(63L, n - 1L)) {
            val state = recordingState(intProblem(arrayOf(IntDomain(0, upper), IntDomain(0, n - 1L))))
            val arcs = CandidateArcs(IntArray(n).also { it[0] = 1 })
            arcs.indexReversed(state)
            for (forward in listOf(true, false)) {
                var polls = 0
                state.finiteWork.cancellation = ExecutionControl { ++polls >= 2 }

                assertFailsWith<FinitePropagationInterrupted> { arcs.reached(state, root = 0, forward) }
                state.finiteWork.cancellation = ExecutionControl.Never

                assertTrue(arcs.reached(state, root = 0, forward).all { it })
            }
        }
    }
}
