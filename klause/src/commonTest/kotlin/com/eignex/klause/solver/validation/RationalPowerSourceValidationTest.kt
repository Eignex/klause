package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertIs

class RationalPowerSourceValidationTest {
    @Test
    fun `a wide dyadic exponent should accept a point within the absolute band`() {
        val exponent = requireNotNull(BigFraction.ofDouble(0.1))
        val function = SourceRationalPower(0, 1, 2, exponent)
        val values = listOf(BigFraction.ofLong(2L), requireNotNull(BigFraction.ofDouble(1.07177346)))
        val absolute = BigFraction.ofLong(100_000_000L).reciprocal()

        val checked = function.checkValue(values, absolute, BigFraction.ZERO, ExecutionControl.Never)

        assertIs<RationalPowerCheck.Accepted>(checked)
    }

    @Test
    fun `a negative power should reject zero even with result tolerance`() {
        val function = SourceRationalPower(0, 1, 2, BigFraction.MINUS_ONE)
        val values = listOf(BigFraction.ZERO, BigFraction.ONE)

        val checked = function.checkValue(values, BigFraction.ONE, BigFraction.ONE, ExecutionControl.Never)

        assertIs<RationalPowerCheck.Rejected>(checked)
    }
}
