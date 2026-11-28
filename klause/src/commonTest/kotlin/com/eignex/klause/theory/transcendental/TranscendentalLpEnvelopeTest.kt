package com.eignex.klause.theory.transcendental

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.TranscendentalFunction
import com.eignex.klause.lp.relaxation.EnvelopeInterval
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertTrue

class TranscendentalLpEnvelopeTest {
    @Test
    fun `a close candidate should still be separated by a bounded exponential cut`() {
        val interval = EnvelopeInterval(q(1, 4), q(3, 4))
        val application = TranscendentalApplication(TranscendentalFunction.EXP, 0, 1, requiresDefinedness = true)
        val envelope = TranscendentalLpEnvelope(application, TranscendentalArithmetic(), interval, positive = true)
        // The candidate lies on the outward rounded lower line and below the original lower line.
        val point = listOf(q(1, 2), q(14_162_407_825, 8_589_934_592))

        val cuts = envelope.refine(point)

        assertTrue(cuts.rows.any { row ->
            var activity = BigFraction.ZERO
            for (index in row.columns.indices) {
                activity += row.coefficients[index] * point[row.columns[index]]
            }
            activity > row.rhs
        })
    }

    private fun q(numerator: Long, denominator: Long): BigFraction =
        BigFraction.ofLong(numerator) * BigFraction.ofLong(denominator).reciprocal()
}
