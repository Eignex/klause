package com.eignex.klause.solver.pipeline

import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.incumbent.Publication
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.minimizingWitnessExchange
import com.eignex.klause.theory.qflra.ExactLiraAssignment
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigInt
import com.eignex.util.numbers.parseBigInt
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs

class OpenTheoryIncumbentsTest {
    @Test
    fun `published exact witnesses should keep their authoritative integer value`() {
        val wide = value("9223372036854775808")
        val ints = arrayOf(wide)
        val assignment = ExactLiraAssignment(booleanArrayOf(true), ints, emptyList())
        val exchange = minimizingWitnessExchange()
        exchange.offer(OpenTheoryAssignment.ExactLira(assignment), wide)

        ints[0] = BIG_ZERO
        assignment.ints[0] = BIG_ZERO
        assignment.bools[0] = false

        val published = checkNotNull(exchange.current())
        assertEquals(published.objective.toString(), published.assignment.intValue(0))
        assertEquals(true, published.assignment.boolValue(0))
    }

    private fun witness(x: Long): OpenTheoryAssignment =
        OpenTheoryAssignment.Difference(Sample(BooleanArray(0), longArrayOf(x)))

    private fun value(text: String): BigInt = parseBigInt(text)

    @Test
    fun `a strictly lower value should replace the standing incumbent`() {
        val exchange = minimizingWitnessExchange()
        exchange.offer(witness(7), value("7"))
        val better = witness(3)

        assertIs<Publication.Installed<OpenTheoryAssignment, BigInt>>(exchange.offer(better, value("3")))

        assertEquals(better, exchange.current()?.assignment)
        assertEquals(value("3"), exchange.current()?.objective)
    }
}
