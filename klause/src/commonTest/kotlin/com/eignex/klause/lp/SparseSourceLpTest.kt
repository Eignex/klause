package com.eignex.klause.lp

import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.SourceLpFunding
import com.eignex.klause.lp.engine.checkedLpWitness
import com.eignex.klause.lp.engine.exactColumn
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.rows.ExactRationalInequality
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class SparseSourceLpTest {
    @Test
    fun `unconditional equality compaction should retain both sides of the source equality`() {
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), listOf(BigFraction.ONE, BigFraction.ONE), BigFraction.ONE),
            ExactRationalInequality(intArrayOf(0, 1), listOf(BigFraction.MINUS_ONE, BigFraction.MINUS_ONE),
                BigFraction.MINUS_ONE),
        )
        val prepared = assertNotNull(SparseSourceLp.prepare(rows,
            List(2) { exactColumn() }, List(2) { BigFraction.ZERO }, BigFraction.ZERO,
            rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES).prepared)
        val model = assertNotNull(LpExactState(prepared.model).toWorkingModel())
        val points = listOf(
            listOf(BigFraction.ZERO, BigFraction.ONE),
            listOf(BigFraction.ZERO, BigFraction.ZERO),
            listOf(BigFraction.ONE, BigFraction.ONE),
        )

        assertEquals(1, prepared.model.m)
        for (point in points) {
            assertEquals(point.satisfiesSourceRows(rows), checkedLpWitness(model, point) != null)
        }
    }

    @Test
    fun `equality compaction should require an explicit policy and closed opposing rows`() {
        val upper = ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.ONE)
        val lower = ExactRationalInequality(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.MINUS_ONE)
        val cases = listOf(
            listOf(upper, lower) to SparseSourceLpRowPolicy.IDENTITY,
            listOf(upper, ExactRationalInequality(lower.columns, lower.coefficients, lower.rhs, true)) to
                SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES,
            listOf(upper, ExactRationalInequality(lower.columns, lower.coefficients, BigFraction.ZERO)) to
                SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES,
        )
        for ((rows, policy) in cases) {
            val prepared = assertNotNull(SparseSourceLp.prepare(rows, listOf(exactColumn()),
                listOf(BigFraction.ZERO), BigFraction.ZERO, rowPolicy = policy).prepared)

            assertEquals(2, prepared.model.m)
        }
    }

    @Test
    fun `sparse preparation should preserve exact rows columns and objective`() {
        val third = BigFraction.ofLong(3L).reciprocal()
        val rows = listOf(
            ExactRationalInequality(intArrayOf(0, 1), listOf(third, BigFraction.ZERO), BigFraction.ONE, true),
            ExactRationalInequality(intArrayOf(1), listOf(BigFraction.MINUS_ONE), BigFraction.ZERO),
        )
        val columns = listOf(
            exactColumn(-2L),
            exactColumn(upper = 7L),
        )

        val preparation = SparseSourceLp.prepare(rows, columns, listOf(third, BigFraction.ONE), third)
        val prepared = assertNotNull(preparation.prepared)
        val model = prepared.model

        assertNull(preparation.decline)
        assertEquals(third, model.entries(0).single().number.value)
        assertEquals(1, model.entries(1).single().row)
        assertEquals(columns[0], model.column(0))
        assertEquals(columns[1], model.column(1))
        assertTrue(model.row(0).strict)
        assertTrue(assertNotNull(model.column(2).bounds.lower).strict)
        assertEquals(BigFraction.ONE, model.rhs(0).value)
        assertEquals(third, model.objective.cost(0).value)
        assertEquals(third, model.objective.constant.value)
    }

    @Test
    fun `sparse preparation admits wide scalars within the work grant`() {
        val wide = BigFraction.ofInteger(BIG_ONE shl 4200)
        val rows = listOf(ExactRationalInequality(intArrayOf(0), listOf(BigFraction.ONE), wide))

        val admitted = SparseSourceLp.prepare(rows, listOf(exactColumn()), listOf(BigFraction.ZERO),
            BigFraction.ZERO)
        val tightlyFunded = SparseSourceLp.prepare(rows, listOf(exactColumn()), listOf(BigFraction.ZERO),
            BigFraction.ZERO, workLimit = 10L)

        assertEquals(wide, assertNotNull(admitted.prepared).model.rhs(0).value)
        assertNull(tightlyFunded.prepared)
        assertEquals(SparseSourceLpDecline.WORK, tightlyFunded.decline)
    }

    @Test
    fun `sparse preparation rejects a column outside the model`() {
        val row = ExactRationalInequality(intArrayOf(1), listOf(BigFraction.ONE), BigFraction.ONE)

        val result = SparseSourceLp.prepare(
            listOf(row), listOf(exactColumn()), listOf(BigFraction.ONE), BigFraction.ZERO,
        )

        assertNull(result.prepared)
        assertEquals(SparseSourceLpDecline.SHAPE, result.decline)
    }

    @Test
    fun `a declined optional sparse allocation should leave room for a smaller query`() {
        val funding = SourceLpFunding(100_000L, 2_000L).also { it.grant(100_000L) }
        val budget = SourceLpBudget(funding = funding)
        var decline: SparseSourceLpDecline? = null
        fun admit(variables: Int) = budget.admitSparse(ExecutionControl.Never) { token ->
            SparseSourceLp.prepare(emptyList(), List(variables) { exactColumn() },
                List(variables) { BigFraction.ZERO }, BigFraction.ZERO, token,
                workLimit = funding.remainingWork, allocationLimit = funding.remainingAllocation)
                .also { decline = it.decline }
        }

        assertNull(admit(8))
        assertEquals(SparseSourceLpDecline.ALLOCATION, decline)

        assertNotNull(admit(1)).close()
        assertFalse(funding.exhausted)
    }

    @Test
    fun `sparse admission should resume without reserving or consuming another operation`() {
        val funding = SourceLpFunding(Long.MAX_VALUE, Long.MAX_VALUE).also { it.grant(Long.MAX_VALUE) }
        val budget = SourceLpBudget(maxOperations = 1, funding = funding)
        val admission = assertNotNull(budget.admitSparse(ExecutionControl.Never) { token ->
            SparseSourceLp.prepare(emptyList(), listOf(exactColumn()), listOf(BigFraction.ONE), BigFraction.ZERO, token)
        })
        val allocated = funding.allocated

        assertNotNull(budget.resumeSparse(admission, ExecutionControl.Never) { Unit })
        assertEquals(allocated, funding.allocated)
        assertFalse(budget.reserveQuery(ExecutionControl.Never))
        admission.close()
        assertNull(budget.resumeSparse(admission, ExecutionControl.Never) { true })
    }
}
