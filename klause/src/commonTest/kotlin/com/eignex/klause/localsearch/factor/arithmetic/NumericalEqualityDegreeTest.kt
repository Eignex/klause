package com.eignex.klause.localsearch.factor.arithmetic

import com.eignex.klause.localsearch.factor.compressViolation
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class NumericalEqualityDegreeTest {
    @Test
    fun `non finite operands should remain positive even when soft cap is zero`() {
        val nonFinite = doubleArrayOf(Double.POSITIVE_INFINITY, Double.NEGATIVE_INFINITY, Double.NaN)
        for (cap in intArrayOf(0, 16, Int.MAX_VALUE)) {
            val expected = compressViolation(Long.MAX_VALUE, cap)
            assertTrue(expected > 0, "cap=$cap")
            for (value in nonFinite) {
                assertEquals(expected, numericalEqualityDegree(value, 0.0, cap), "expected=$value cap=$cap")
                assertEquals(expected, numericalEqualityDegree(0.0, value, cap), "actual=$value cap=$cap")
            }
        }
    }
}
