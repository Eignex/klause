package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class LpBasisTest {
    @Test
    fun `headings should be ordered unique and owned`() {
        val headings = mutableListOf(2, 1)
        val statuses = mutableListOf(VarStatus.AT_LOWER, VarStatus.BASIC, VarStatus.BASIC)
        val basis = ExactLpBasis(headings, statuses)

        headings.reverse()
        statuses[1] = VarStatus.FREE

        assertEquals(2, basis.heading(0))
        assertEquals(1, basis.heading(1))
        assertEquals(VarStatus.BASIC, basis.status(1))
        assertFailsWith<IllegalArgumentException> {
            ExactLpBasis(
                listOf(1, 1),
                listOf(VarStatus.AT_LOWER, VarStatus.BASIC),
            )
        }
        assertFailsWith<IllegalArgumentException> { ExactLpBasis(listOf(2), listOf(VarStatus.BASIC)) }
        assertFailsWith<IllegalArgumentException> { ExactLpBasis(emptyList(), listOf(VarStatus.BASIC)) }
    }

    @Test
    fun `nonbasic seats should require an existing closure side`() {
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val one = ExactLpSide(ExactLpNumber.of(1L))
        val cases = listOf(
            Triple(ExactLpBounds(lower = zero), VarStatus.AT_LOWER, true),
            Triple(ExactLpBounds(upper = one), VarStatus.AT_UPPER, true),
            Triple(ExactLpBounds(upper = one), VarStatus.AT_LOWER, false),
            Triple(ExactLpBounds(lower = zero), VarStatus.AT_UPPER, false),
            Triple(ExactLpBounds(), VarStatus.FREE, true),
            Triple(ExactLpBounds(lower = zero), VarStatus.FREE, false),
            Triple(ExactLpBounds(zero, zero), VarStatus.FIXED, true),
            Triple(ExactLpBounds(zero, one), VarStatus.FIXED, false),
            Triple(ExactLpBounds(zero.copy(strict = true), one), VarStatus.AT_LOWER, true),
            Triple(ExactLpBounds(zero, one.copy(strict = true)), VarStatus.AT_UPPER, true),
        )
        for ((bounds, status, valid) in cases) {
            val model = exactModel(listOf(ExactLpColumn(bounds)))
            val basis = ExactLpBasis(emptyList(), listOf(status))

            assertEquals(valid, basis.validFor(model), "$bounds at $status")
            assertEquals(status, basis.status(0))
            assertTrue(model.sameAuthority(model.copy()))
        }
    }

    @Test
    fun `crossed or strict equal bounds should admit no valid basis`() {
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        for (bounds in listOf(
            ExactLpBounds(zero.copy(strict = true), zero),
            ExactLpBounds(zero, zero.copy(strict = true)),
            ExactLpBounds(ExactLpSide(ExactLpNumber.of(1L)), zero),
        )) {
            val model = exactModel(listOf(ExactLpColumn(bounds)))

            assertFalse(bounds.consistent)
            assertFalse(bounds.fixed)
            assertFalse(ExactLpBasis(emptyList(), listOf(VarStatus.FIXED)).validFor(model))
        }
    }
}
