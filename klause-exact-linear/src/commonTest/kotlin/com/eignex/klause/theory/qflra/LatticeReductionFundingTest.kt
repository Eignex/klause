package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LatticeReductionFundingTest {
    private fun funding(quantum: Long) = LatticeReductionFunding({ LpSolveContext.Production }, quantum) {}

    private fun LatticeReductionFunding.spend(work: Long, result: ExactLiraReduction): ExactLiraReduction =
        attempt({ budget: SourceLpBudget ->
            budget.observe(floatWork = work)
            result
        }) { ExactLiraReduction.Interrupted }

    @Test
    fun `a reduction that runs out of work should wait until the search has earned a larger attempt`() {
        val funding = funding(quantum = 100L)

        funding.spend(100L, ExactLiraReduction.Interrupted)
        val early = funding.spend(0L, ExactLiraReduction.Infeasible)
        funding.observeSearch(1_000L)
        val funded = funding.spend(0L, ExactLiraReduction.Infeasible)

        assertEquals(ExactLiraReduction.Interrupted, early)
        assertEquals(ExactLiraReduction.Infeasible, funded)
    }

    @Test
    fun `a reduction that stops with work left should be final for its rows`() {
        val funding = funding(quantum = 100L)

        funding.spend(10L, ExactLiraReduction.Interrupted)

        assertFalse(funding.exhausted)
    }

    @Test
    fun `the fallback should keep a share of the work when the reduction spends its own`() {
        val funding = funding(quantum = 100L)

        val result = funding.attempt({ budget ->
            budget.observe(floatWork = 60L)
            ExactLiraReduction.Interrupted
        }) { budget -> if (budget.paused) ExactLiraReduction.Interrupted else ExactLiraReduction.Infeasible }

        assertEquals(ExactLiraReduction.Infeasible, result)
        assertFalse(funding.exhausted)
    }

    @Test
    fun `an underfunded reduction should finish once the search has spent enough`() {
        val funding = funding(quantum = 1L)
        val rows = listOf(listOf(1L, 5L, -6L), listOf(5L, 1L, -6L)).flatMap { coefficients ->
            listOf(
                ExactRationalInequality(intArrayOf(0, 1, 2), coefficients.map { BigFraction.ofLong(it) },
                    BigFraction.ofLong(2L)),
                ExactRationalInequality(intArrayOf(0, 1, 2), coefficients.map { BigFraction.ofLong(-it) },
                    BigFraction.MINUS_ONE),
            )
        } + ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.ofLong(5L))
        fun reduce() = reduceToBounded(rows, 0, 3, funding, ExecutionControl.Never)

        val first = reduce()
        val firstExhausted = funding.exhausted
        var result = first
        repeat(40) {
            if (funding.exhausted) {
                funding.observeSearch(1_000L shl it)
                result = reduce()
            }
        }

        assertEquals(ExactLiraReduction.Interrupted, first)
        assertTrue(firstExhausted)
        assertEquals(ExactLiraReduction.Infeasible, result)
    }

    @Test
    fun `search budget work should spend the grant and back off when exhausted`() {
        val funding = funding(quantum = 100L)

        assertTrue(funding.hasAvailableWork)
        funding.spend(20L, ExactLiraReduction.Infeasible)
        funding.searchBudget.observe(floatWork = 80L)
        funding.completeSearch(productive = false)

        assertTrue(funding.searchBudget.paused)
        assertTrue(funding.exhausted)
        assertFalse(funding.hasAvailableWork)
        funding.observeSearch(150L)
        assertFalse(funding.hasAvailableWork)
        funding.observeSearch(50L)
        assertTrue(funding.hasAvailableWork)
    }
}
