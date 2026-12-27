package com.eignex.klause.factor.global

import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.assignAndRecompute
import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import kotlin.random.Random
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class AllDifferentInvariantJvmTest {
    private fun allocatedBytes(block: () -> Unit): Long? {
        val bean = ManagementFactory.getThreadMXBean() as? ThreadMXBean ?: return null
        if (!bean.isThreadAllocatedMemorySupported) return null
        if (!bean.isThreadAllocatedMemoryEnabled) bean.isThreadAllocatedMemoryEnabled = true
        val thread = Thread.currentThread().threadId()
        val before = bean.getThreadAllocatedBytes(thread)
        block()
        return bean.getThreadAllocatedBytes(thread) - before
    }

    @Test
    fun `walking distinct values should keep heap growth bounded across a long walk`() {
        val problem = intProblem(AllDifferent(intArrayOf(0, 1)), IntDomain(0, 10_000), IntDomain(0, 0))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignAndRecompute(1L, 0L)
        val invariant = state.factors[0]

        for (value in 2L..9L) {
            state.assignment.setInt(0, value)
            assertEquals(0, invariant.applyIntSet(state, 0, 0, value - 1L))
        }

        val bytes = allocatedBytes {
            for (value in 10L..4105L) {
                state.assignment.setInt(0, value)
                assertEquals(0, invariant.applyIntSet(state, 0, 0, value - 1L))
            }
        } ?: return

        assertFalse(invariant.isViolated(state, 0))
        assertTrue(bytes < 16_384L, "expected bounded allocation across 4096 distinct values, saw $bytes bytes")
    }

    @Test
    fun `optional presence flips and probes across distinct values should keep heap growth bounded`() {
        val factor = AllDifferent(
            vars = intArrayOf(0, 1),
            presents = intArrayOf(Lit.make(0, true), Lit.make(1, true)),
        )
        val problem = Problem(2, 2, arrayOf(IntDomain(0, 20_000), IntDomain(0, 0)), arrayOf(factor))
        val state = LocalSearchState(LocalSearchModel.open(problem), Random(0))
        state.assignment.setBool(0, false)
        state.assignment.setBool(1, true)
        state.assignAndRecompute(1L, 0L)
        val invariant = state.factors[0]

        for (value in 2L..512L) {
            state.assignment.setInt(0, value)
            assertEquals(0, invariant.deltaIfBoolFlipped(state, 0, 0))
        }

        val flipBytes = allocatedBytes {
            for (value in 1000L until 1000L + 4096L) {
                state.assignment.setInt(0, value)
                state.assignment.setBool(0, true)
                assertEquals(0, invariant.applyBoolFlip(state, 0, 0))
                state.assignment.setBool(0, false)
                assertEquals(0, invariant.applyBoolFlip(state, 0, 0))
            }
        } ?: return

        val repeatedProbeBytes = allocatedBytes {
            state.assignment.setInt(0, 1L)
            repeat(4096) {
                assertEquals(0, invariant.deltaIfBoolFlipped(state, 0, 0))
            }
        } ?: return

        val distinctProbeBytes = allocatedBytes {
            for (value in 10_000L until 10_000L + 4096L) {
                state.assignment.setInt(0, value)
                assertEquals(0, invariant.deltaIfBoolFlipped(state, 0, 0))
            }
        } ?: return

        assertFalse(invariant.isViolated(state, 0))
        assertTrue(flipBytes < 16_384L, "expected bounded allocation across flips, saw $flipBytes bytes")
        assertTrue(
            distinctProbeBytes <= repeatedProbeBytes + 32_768L,
            "probe allocation grew: distinct=$distinctProbeBytes repeated=$repeatedProbeBytes",
        )
    }
}
