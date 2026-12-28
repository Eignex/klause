package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertNotNull
import kotlin.test.assertNull

class LpEngineTuningTest {
    @Test
    fun `tuned engine factory should preserve scalar fork capability and solve cleanly`() {
        val tuning = LpEngineTuning.DEFAULT.copy(
            defaultRefactorUpdateLimit = 32,
            minCrashPivotRatio = 0.05,
            primalRefreshInterval = 32,
            dualStallThreshold = 4,
            refactorRelativeResidualTolerance = 1e-7,
        )
        val context = LpSolveContext.finite(numerical = false, tuning = tuning)
        val factory = context.tunedEngineFactory
        assertIs<LpScalarForkFactory>(factory)
        assertIs<LpScalarAdoptionFactory>(factory)

        val model = LpBuilder().apply {
            addVar(0L, 10L, cost = 2L)
            addVar(0L, 10L, cost = 3L)
            addRow(intArrayOf(0, 1), longArrayOf(1L, 1L), Relation.GE, 4L)
        }.build(Sense.MINIMIZE)

        val certified = solveAndCertify(model, context = context)
        assertEquals(LpVerdict.ATTAINED_OPTIMUM, certified.verdict)
        assertEquals(BigFraction.ofLong(8L), certified.witness?.objective)
    }

    @Test
    fun `scalar rational reconstruction should honor overridden max terms`() {
        assertNull(reconstructRational(13.0 / 21.0, maxTerms = 1))
        val reconstructed = assertNotNull(reconstructRational(13.0 / 21.0, maxTerms = 20))
        assertEquals(13L, reconstructed.numerator)
        assertEquals(21L, reconstructed.denominator)
    }

    @Test
    fun `integer vector reconstruction should honor overridden max denominator`() {
        assertNull(reconstructIntegerVector(doubleArrayOf(1.0 / 7.0, 2.0 / 7.0), maxDenominator = 5L))
        val vector = assertNotNull(
            reconstructIntegerVector(doubleArrayOf(1.0 / 7.0, 2.0 / 7.0), maxDenominator = 10L),
        )
        assertEquals(listOf(1L, 2L), vector.toList())
    }
}
