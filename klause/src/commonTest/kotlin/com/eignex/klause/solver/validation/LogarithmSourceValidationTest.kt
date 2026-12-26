package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceLogarithmFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class LogarithmSourceValidationTest {
    @Test
    fun `logarithm validation should refine past 18 terms for tight tolerances`() {
        val targetWidth = BigFraction.of(BIG_ONE, BIG_ONE shl 100)

        val interval = assertNotNull(
            logarithmValueBounds(BigFraction.ofLong(2L), ExecutionControl.Never) {
                it.upper - it.lower <= targetWidth
            },
        )

        assertTrue(interval.upper - interval.lower <= targetWidth)
    }

    @Test
    fun `logarithm witness check should accept exact rational base power at zero tolerance`() {
        val function = SourceLogarithmFunction(0, 1, 2, base = BigFraction.ofLong(2L))
        val values = listOf(BigFraction.ofLong(4L), BigFraction.ofLong(2L))
        var recorded = BigFraction.ONE

        val result = checkSourceFunctionWitnesses(
            listOf(function),
            values,
            BigFraction.ZERO,
            BigFraction.ZERO,
            ExecutionControl.Never,
            { false },
        ) { recorded = it }

        assertNull(result)
        assertEquals(BigFraction.ZERO, recorded)
    }

    @Test
    fun `logarithm validation should stop when caller work budget expires`() {
        val targetWidth = BigFraction.of(BIG_ONE, BIG_ONE shl 200)
        var spent = 0L
        val stop = ExecutionControl({ spent >= 50L }, WorkMeter { spent += it })

        val interval = logarithmValueBounds(BigFraction.ofLong(2L), stop) {
            it.upper - it.lower <= targetWidth
        }

        assertNull(interval)
        assertTrue(spent >= 50L)
    }

    @Test
    fun `logarithm witness check should accept unit relative tolerance at zero without refining indefinitely`() {
        val function = SourceLogarithmFunction(0, 1, 2)
        val values = listOf(BigFraction.ofLong(2L), BigFraction.ZERO)
        var spent = 0L
        val stop = ExecutionControl({ spent >= 5_000L }, WorkMeter { spent += it })

        val result = checkSourceFunctionWitnesses(
            listOf(function),
            values,
            BigFraction.ZERO,
            BigFraction.ONE,
            stop,
            { false },
        ) {}

        assertNull(result)
    }
}
