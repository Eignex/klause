package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtCoordinateRepairCensusTest {
    @Test
    fun `a negative affine coefficient should reverse the displacement side`() {
        val census = census()
        census.inspect(0, null, ExactLpBounds(upper = ExactLpSide(ExactLpNumber.of(-1L))), null)
        census.inspect(1, negativeTerm, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L), strict = true)), null)

        assertEquals(SmtCoordinateRepairDisposition.REPAIRABLE, census.finish())
    }

    @Test
    fun `a strict displacement endpoint should exclude a shared boundary`() {
        val census = census()
        census.inspect(0, null, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L))), null)
        census.inspect(1, negativeTerm, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(-1L), strict = true)), null)

        assertEquals(SmtCoordinateRepairDisposition.NO_INTERVAL, census.finish())
    }

    private val negativeTerm = mapOf(0 to BigFraction.ofLong(-1L))

    private fun census() = SmtCoordinateRepairCensus(listOf(BigFraction.ZERO), 1, ExecutionControl.Never)
}
