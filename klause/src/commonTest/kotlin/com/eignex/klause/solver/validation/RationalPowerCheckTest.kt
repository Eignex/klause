package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceRationalPower
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertIs
import kotlin.test.assertNull
import kotlin.test.assertTrue

class RationalPowerCheckTest {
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

    @Test
    fun `rational power check should validate exact powers wider than 65536 bits`() {
        val function = SourceRationalPower(0, 1, 2, BigFraction.ofLong(70_000L))
        val expected = BigFraction.of(BIG_ONE shl 70_000, BIG_ONE)
        val values = listOf(BigFraction.ofLong(2L), expected)

        val checked = function.checkValue(values, BigFraction.ZERO, BigFraction.ZERO, ExecutionControl.Never)

        assertIs<RationalPowerCheck.Accepted>(checked)
    }

    @Test
    fun `rational power check should stop when caller work budget expires`() {
        val function = SourceRationalPower(0, 1, 2, BigFraction.ofLong(70_000L))
        val expected = BigFraction.of(BIG_ONE shl 70_000, BIG_ONE)
        val values = listOf(BigFraction.ofLong(2L), expected)
        var spent = 0L
        val stop = ExecutionControl({ spent >= 100L }, WorkMeter { spent += it })

        val checked = function.checkValue(values, BigFraction.ZERO, BigFraction.ZERO, stop)

        assertNull(checked)
        assertTrue(spent >= 100L)
    }
}
