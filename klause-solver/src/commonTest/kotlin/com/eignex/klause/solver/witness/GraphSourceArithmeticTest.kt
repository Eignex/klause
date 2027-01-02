package com.eignex.klause.solver.witness

import com.eignex.klause.arithmetic.nonlinear.RationalEnclosure
import com.eignex.klause.arithmetic.nonlinear.certifiedOr
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.real.CircularFunction
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertNotEquals
import kotlin.test.assertNull
import kotlin.test.assertTrue

class GraphSourceArithmeticTest {
    @Test
    fun `graph source comparison should refine past 128 terms under caller control`() {
        val half = BigFraction.ofLong(2L).reciprocal()
        val deepEnclosure = TranscendentalArithmetic().atan(RationalEnclosure.point(half), terms = 140)
        val midpoint = (deepEnclosure.lower + deepEnclosure.upper) * half
        val arithmetic = GraphSourceArithmetic(ExecutionControl.Never)
        val atanHalf = arithmetic.circular(CircularFunction.ATAN, arithmetic.rational(half))

        val order = arithmetic.compare(atanHalf, arithmetic.rational(midpoint))

        assertNotEquals(0, order)

        var spent = 0L
        val bounded = GraphSourceArithmetic(ExecutionControl({ spent >= 500L }, WorkMeter { spent += it }))
        val stopped = certifiedOr<Int?>(null) { bounded.compare(atanHalf, bounded.rational(midpoint)) }
        assertNull(stopped)
        assertTrue(spent >= 500L)
    }
}
