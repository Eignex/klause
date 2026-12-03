package com.eignex.klause.theory.qflra

import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals

class SmtPointSegmentCensusTest {
    @Test
    fun `opposing violations should admit an interior segment point`() {
        val census = segment()
        census.restrict(0, null, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L))))

        val accepted = census.restrict(1, null, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L))))

        assertEquals(true, accepted)
    }

    @Test
    fun `a strict side should exclude the only shared segment point`() {
        val census = segment()
        census.restrict(0, null, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L))))

        val accepted = census.restrict(1, null, ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(1L), strict = true)))

        assertEquals(false, accepted)
    }

    private fun segment() = SmtPointSegmentCensus(
        listOf(BigFraction.ZERO, BigFraction.ofLong(2L)),
        listOf(BigFraction.ofLong(2L), BigFraction.ZERO),
        ExecutionControl.Never,
    )
}
