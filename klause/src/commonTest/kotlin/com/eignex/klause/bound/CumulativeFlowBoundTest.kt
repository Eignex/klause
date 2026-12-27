package com.eignex.klause.bound

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CumulativeFlowBoundTest {

    private fun problem(n: Int, spanHi: Int, durations: LongArray, resources: LongArray, capacity: Long): Problem =
        intProblem(
            Array(n) { IntDomain(0, spanHi.toLong()) },
            Cumulative(IntArray(n) { it }, durations, resources, capacity),
        )

    @Test
    fun `flow should route overlapping windows across shared breakpoints and idle intervals`() {
        val starts = arrayOf(IntDomain(0, 2), IntDomain(0, 0), IntDomain(7, 7), IntDomain(1, 2))
        val factor = Cumulative(intArrayOf(0, 1, 2, 3), longArrayOf(2, 2, 1, 2), longArrayOf(1, 1, 1, 0), 1)
        val problem = Problem(0, starts.size, starts, arrayOf<Factor>(factor))

        assertFalse(CumulativeFlowBound(problem).check(PropagationSession(problem)).infeasible)
    }

    @Test
    fun `flow bound should not flag a feasible cumulative`() {
        val p = problem(2, 5, longArrayOf(2, 2), longArrayOf(1, 1), capacity = 2)
        assertTrue(!CumulativeFlowBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `flow bound declines an unrepresentable interval width`() {
        val p = intProblem(
            Array(2) { IntDomain(-(1L shl 62), 1L shl 62) },
            Cumulative(intArrayOf(0, 1), longArrayOf(1, 1), longArrayOf(1, 1), capacity = 2),
        )
        assertFalse(CumulativeFlowBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `flow bound should detect a release-deadline window infeasibility`() {
        // Two tasks pinned to start 0 with length 2 put 4 work into a capacity-2 window.
        val p = intProblem(
            arrayOf(IntDomain(0, 0), IntDomain(0, 0)),
            Cumulative(intArrayOf(0, 1), longArrayOf(2, 2), longArrayOf(1, 1), capacity = 1),
        )
        assertTrue(CumulativeFlowBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `flow bound should explain over-subscription with a well-formed nogood`() {
        val p = problem(3, 3, longArrayOf(3, 3, 3), longArrayOf(1, 1, 1), capacity = 1)
        val clause = CumulativeFlowBound(p).check(PropagationSession(p)).explanation?.invoke()
        assertTrue(clause != null && clause.isNotEmpty())
        assertTrue(clause.all { it >= 0 })
    }

    @Test
    fun `flow bound should detect over-subscription beyond 512 tasks`() {
        val n = 600
        val p = problem(
            n = n,
            spanHi = 0,
            durations = LongArray(n) { 2L },
            resources = LongArray(n) { 1L },
            capacity = 299L,
        )
        assertTrue(CumulativeFlowBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `flow bound should not claim infeasibility when work budget stops max flow early`() {
        val n = 30
        val domains = Array(n) { IntDomain(0L, it.toLong()) }
        val p = intProblem(
            domains,
            Cumulative(IntArray(n) { it }, LongArray(n) { 2L }, LongArray(n) { 1L }, capacity = 1L),
        )
        val outcome = CumulativeFlowBound(p).check(PropagationSession(p), workBudget = 20L)
        assertFalse(outcome.infeasible)
        assertFalse(outcome.completed)
    }

    @Test
    fun `flow bound should accept a deep feasible augmenting chain without overflowing the stack`() {
        val chain = 12_000
        val n = chain + 1
        val domains = Array(n) { i ->
            if (i < chain) IntDomain(i.toLong(), i.toLong() + 1L) else IntDomain(0L, 1L)
        }
        val p = intProblem(
            domains,
            Cumulative(IntArray(n) { it }, LongArray(n) { 1L }, LongArray(n) { 1L }, capacity = 1L),
        )
        val session = PropagationSession(Problem(0, n, domains.copyOf(), emptyArray()))

        val outcome = CumulativeFlowBound(p).check(session)

        assertFalse(outcome.infeasible)
        assertTrue(outcome.completed)
    }
}
