package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceEuclideanNorm
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class EuclideanNormSourceValidationTest {
    private val norm = SourceEuclideanNorm(2, 3, listOf(0, 1))

    @Test
    fun `a Euclidean norm should accept the relative result boundary`() {
        val values = listOf(3L, -4L, 6L).map(BigFraction::ofLong)
        val relative = BigFraction.of(BIG_ONE, bigIntOf(11L))

        val violation = norm.violation(values, BigFraction.ZERO, relative, ExecutionControl.Never)

        assertNotNull(violation)
    }

    @Test
    fun `a Euclidean norm should reject a negative result outside absolute slack`() {
        val values = listOf(3L, -4L, -5L).map(BigFraction::ofLong)
        val absolute = BigFraction.ofLong(9L)

        val violation = norm.violation(values, absolute, BigFraction.ZERO, ExecutionControl.Never)

        assertNull(violation)
    }

    @Test
    fun `a Euclidean norm should recognize an exact result`() {
        val values = listOf(3L, -4L, 5L).map(BigFraction::ofLong)

        val violation = norm.violation(values, BigFraction.ONE, BigFraction.ZERO, ExecutionControl.Never)

        assertEquals(BigFraction.ZERO, violation)
    }
}
