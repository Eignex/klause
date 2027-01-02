package com.eignex.klause.lp.engine

import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class ExactPointFeasibleTest {
    @Test
    fun `near zero equalities should remain contradictory for every point candidate`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 1.0)
            addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.EQ, 0.0)
            addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.EQ, 1e-10)
        }.build(Sense.MINIMIZE)

        for (candidate in listOf(0.0, 1e-10)) {
            assertNull(exactPointWitness(model, doubleArrayOf(candidate)))
            assertNull(exactPointWitness(model, doubleArrayOf(candidate)))
        }
    }

    @Test
    fun `a binary decimal projection should not count as a parsed decimal witness`() {
        val model = LpBuilder().apply {
            val x = addRealVar(0.0, 1.0)
            addRealRow(intArrayOf(x), doubleArrayOf(1.0), Relation.EQ, 0.1)
        }.build(Sense.MINIMIZE)
        val decimal = BigFraction.of(BIG_ONE, bigIntOf(10))

        val witness = assertNotNull(exactPointWitness(model, doubleArrayOf(0.1)))

        assertEquals(BigFraction.ofDouble(0.1), witness.primal.single())
        assertTrue(witness.primal.single() != decimal)
        assertNull(checkedLpWitness(model, listOf(decimal)))
    }
}
