package com.eignex.klause.lp

import com.eignex.klause.ir.ExactOrderedTerms
import com.eignex.klause.ir.ExactRowTermPool
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.LinearRow
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.RealConstants
import com.eignex.klause.ir.RealConsts
import com.eignex.klause.ir.TaggedLinearRow
import com.eignex.klause.ir.Term
import com.eignex.klause.ir.exactForm
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertSame
import kotlin.test.assertTrue

class ExactFactorComparisonTest {
    @Test
    fun `Boolean independent comparisons should retain strict complements`() {
        val row = LinearRow.ofColumns(intArrayOf(), intArrayOf(0),
            RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(2.0)), 3.0, true), LinearOp.LE)
        val form = row.exactForm(1)

        val positive = form.comparison(true) { error("no Boolean input") }
        val negative = form.comparison(false) { error("no Boolean input") }

        assertEquals(BigFraction.ofLong(3), positive.bound)
        assertEquals(LinearOp.LE, positive.op)
        assertTrue(positive.strict)
        assertEquals(positive.bound, negative.bound)
        assertEquals(LinearOp.GE, negative.op)
        assertFalse(negative.strict)
    }

    @Test
    fun `a strict integer complement should tighten to its neighbouring integer`() {
        val form = LinearRow.ofInts(intArrayOf(0, 1), longArrayOf(2L, -1L), LinearOp.LE, 5L).exactForm(0)

        val tightened = form.comparison(false) { error("no Boolean input") }.integerTightened()

        assertEquals(LinearOp.GE, tightened.op)
        assertFalse(tightened.strict)
        assertEquals(BigFraction.ofLong(6), tightened.bound)
    }

    @Test
    fun `a strict comparison over a real should stay strict`() {
        val row = LinearRow.ofColumns(intArrayOf(), intArrayOf(0),
            RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(2.0)), 3.0, true), LinearOp.LE)

        val comparison = row.exactForm(1).comparison(true) { error("no Boolean input") }

        assertSame(comparison, comparison.integerTightened())
    }

    @Test
    fun `comparisons should use current Boolean contributions`() {
        val row = TaggedLinearRow(intArrayOf(Term.ofLit(Lit.make(0, true)), Term.ofRealVar(0)),
            RealConstants(RealConsts(doubleArrayOf(2.0)), RealConsts(doubleArrayOf(1.0)), 3.0, false), LinearOp.LE)
        val form = row.exactForm(1)

        val bounds = listOf(false, true, false).map { value -> form.comparison(true) { value }.bound }

        assertEquals(listOf(3L, 1L, 3L).map(BigFraction::ofLong), bounds)
    }

    @Test
    fun `retained comparisons should preserve hint scalar admission`() {
        val row = LinearRow.ofColumns(intArrayOf(), intArrayOf(0),
            RealConstants(RealConsts(doubleArrayOf()), RealConsts(doubleArrayOf(2.0)), 3.0, false), LinearOp.LE)
        val form = row.exactForm(1)
        form.comparison(true) { false }

        val comparison = form.hintComparison({ null }, { it != BigFraction.ofLong(2) }, { _, _ -> true })

        assertNull(comparison)
    }

    @Test
    fun `term pool should merge unsorted duplicate columns and share ordered terms`() {
        val pool = ExactRowTermPool()
        val canonical = LinearRow.ofInts(intArrayOf(0, 2), longArrayOf(3L, -1L), LinearOp.LE, 5L)
        val duplicate = LinearRow.ofInts(intArrayOf(2, 0, 1, 0, 1), longArrayOf(-1L, 1L, 4L, 2L, -4L), LinearOp.GE, 7L)

        val first = canonical.exactForm(realColumns = 1, pool = pool)
        val second = duplicate.exactForm(realColumns = 1, pool = pool)

        assertSame(first.ordered, second.ordered)
        assertContentEquals(intArrayOf(1, 3), second.ordered.columns)
        assertEquals(listOf(BigFraction.ofLong(3), BigFraction.MINUS_ONE), second.ordered.coefficients)
        assertEquals(
            listOf(BigFraction.ofLong(-3), BigFraction.ONE),
            second.ordered.negatedRow(BigFraction.ZERO, false).coefficients,
        )
    }

    @Test
    fun `term pool should share empty ordered terms when coefficients cancel`() {
        val pool = ExactRowTermPool()
        val cancelling = LinearRow.ofInts(intArrayOf(0, 0), longArrayOf(1L, -1L), LinearOp.EQ, 0L)

        val form = cancelling.exactForm(realColumns = 0, pool = pool)

        assertSame(ExactOrderedTerms.EMPTY, form.ordered)
        assertTrue(form.ordered.isEmpty())
    }
}
