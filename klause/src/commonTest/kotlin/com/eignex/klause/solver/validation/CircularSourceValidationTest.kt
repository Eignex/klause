package com.eignex.klause.solver.validation

import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.shl
import kotlin.test.Test
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class CircularSourceValidationTest {
    @Test
    fun `one shot cancellation should interrupt circular point refinement`() {
        val function = SourceCircularFunction(0, 1, 2, CircularFunction.SIN)
        val argument = BigFraction.ofLong(2).reciprocal()
        var polls = 0

        val enclosure = function.circularValueBounds(argument, BigFraction.ZERO, ExecutionControl { ++polls == 1 })

        assertNull(enclosure)
    }

    @Test
    fun `circular validation should refine past 64 terms when target width requires it`() {
        val function = SourceCircularFunction(0, 1, 2, CircularFunction.ATAN)
        val argument = BigFraction.ofLong(2).reciprocal()
        val targetWidth = BigFraction.of(BIG_ONE, BIG_ONE shl 150)

        val enclosure = assertNotNull(function.circularValueBounds(argument, targetWidth, ExecutionControl.Never))

        assertTrue(enclosure.upper - enclosure.lower <= targetWidth)
    }
}
