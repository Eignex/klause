package com.eignex.klause.solver.theory
import com.eignex.klause.ir.linear.asFraction
import com.eignex.klause.solution.Sample
import com.eignex.klause.solution.rationalSample
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class OpenTheoryIncumbentsTest {
    @Test
    fun `published exact witnesses should keep their authoritative integer value`() {
        val wide = parseBigInt("9223372036854775808")
        val bools = booleanArrayOf(true)
        val ints = mutableListOf(wide)
        val sample = rationalSample(bools, ints, emptyList())
        val exchange = minimizingWitnessExchange()
        exchange.offer(OpenTheoryAssignment.Sampled(sample), wide.asFraction())

        ints[0] = BIG_ZERO
        bools[0] = false
        sample.bools[0] = false

        val published = checkNotNull(exchange.current())
        assertEquals(published.objective.toString(), published.assignment.intValue(0))
        assertEquals(true, published.assignment.boolValue(0))
    }

    private fun witness(x: Long): OpenTheoryAssignment =
        OpenTheoryAssignment.Sampled(Sample(BooleanArray(0), longArrayOf(x)))

    @Test
    fun `a strictly lower value should replace the standing incumbent`() {
        val exchange = minimizingWitnessExchange()
        exchange.offer(witness(7), BigFraction.ofLong(7))
        val better = witness(3)

        val published = exchange.offer(better, BigFraction.ofLong(3))

        assertIs<Publication.Installed<OpenTheoryAssignment, BigFraction>>(published)
        assertEquals(better, exchange.current()?.assignment)
        assertEquals(BigFraction.ofLong(3), exchange.current()?.objective)
    }
}
