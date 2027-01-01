package com.eignex.klause.lp.engine

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse

class LpBasisTest {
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
            val basis = Basis(intArrayOf(), arrayOf(status))

            assertEquals(valid, basis.validFor(model), "$bounds at $status")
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
            assertFalse(Basis(intArrayOf(), arrayOf(VarStatus.FIXED)).validFor(model))
        }
    }
}
