package com.eignex.klause.solver.validation

import com.eignex.klause.arithmetic.transcendental.CircularFunction
import com.eignex.klause.ir.SourceCircularFunction
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertNull

class CircularSourceValidationTest {
    @Test
    fun `one shot cancellation should interrupt circular point refinement`() {
        val function = SourceCircularFunction(0, 1, 2, CircularFunction.SIN)
        val argument = BigFraction.ofLong(2).reciprocal()
        var polls = 0

        val enclosure = function.circularValueBounds(argument, BigFraction.ZERO, ExecutionControl { ++polls == 1 })

        assertNull(enclosure)
    }
}
