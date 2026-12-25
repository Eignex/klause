package com.eignex.klause.bound

import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.intProblem
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.PropagationSession
import kotlin.test.Test
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CumulativeEnergeticBoundTest {

    private fun problem(n: Int, spanHi: Int, durations: LongArray, resources: LongArray, capacity: Long): Problem =
        intProblem(
            Array(n) { IntDomain(0, spanHi.toLong()) },
            Cumulative(IntArray(n) { it }, durations, resources, capacity),
        )

    @Test
    fun `energetic bound should not flag a feasible cumulative`() {
        val p = problem(2, 5, longArrayOf(2, 2), longArrayOf(1, 1), capacity = 2)
        assertTrue(!CumulativeEnergeticBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `energetic bound should detect over-subscription with durations beyond Int range`() {
        val p = problem(2, 5, longArrayOf(3_000_000_000L, 3_000_000_000L), longArrayOf(1, 1), capacity = 1)
        assertTrue(CumulativeEnergeticBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `energetic bound should explain over-subscription with bound atoms`() {
        val p = problem(3, 3, longArrayOf(3, 3, 3), longArrayOf(1, 1, 1), capacity = 1)
        val clause = CumulativeEnergeticBound(p).check(PropagationSession(p)).explanation?.invoke()
        assertTrue(clause != null && clause.isNotEmpty())
        assertTrue(clause.all { it >= 0 })
    }

    @Test
    fun `energetic bound should detect over-subscription beyond 256 tasks`() {
        val n = 300
        val p = problem(
            n = n,
            spanHi = 1,
            durations = LongArray(n) { 2L },
            resources = LongArray(n) { 1L },
            capacity = 150L,
        )
        assertTrue(CumulativeEnergeticBound(p).check(PropagationSession(p)).infeasible)
    }

    @Test
    fun `energetic bound should stop incomplete without pruning under a tiny work budget`() {
        val n = 40
        val domains = Array(n) { IntDomain(it.toLong(), it.toLong()) }
        val p = intProblem(
            domains,
            Cumulative(IntArray(n) { it }, LongArray(n) { 2L }, LongArray(n) { 1L }, capacity = 1L),
        )
        val outcome = CumulativeEnergeticBound(p).check(PropagationSession(p), workBudget = 10L)
        assertFalse(outcome.infeasible)
        assertFalse(outcome.completed)
    }
}
