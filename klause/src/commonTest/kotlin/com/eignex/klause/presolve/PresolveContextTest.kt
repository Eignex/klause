package com.eignex.klause.presolve

import com.eignex.klause.solver.objective.LinearObjective
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull

class PresolveContextTest {
    @Test
    fun `protection exposes only nonzero Boolean weights`() {
        val context = PresolveContext.of(
            LinearObjective(boolWeights = longArrayOf(0, Long.MIN_VALUE, 0, Long.MAX_VALUE, 0)),
        )
        val expected = mapOf(1 to Long.MIN_VALUE, 3 to Long.MAX_VALUE)

        assertNull(context.linearObjective)
        assertEquals(expected, context.objectiveBoolCoeffs)
        assertEquals(expected.entries, context.objectiveBoolCoeffs.entries)
        assertEquals(expected.keys, context.objectiveBoolVars)
        assertFalse(2 in context.objectiveBoolVars)
        assertNull(context.objectiveBoolCoeffs[-1])
        assertNull(context.objectiveBoolCoeffs[5])
    }

    @Test
    fun `objective replacement binds weights to the new Boolean coordinates`() {
        val context = PresolveContext.of(
            LinearObjective(boolWeights = longArrayOf(7, 0, 9)),
            transformObjective = true,
        )
        val replacement = LinearObjective(boolWeights = longArrayOf(0, -7, 0, 11))

        val updated = context.withObjective(replacement)

        assertEquals(mapOf(1 to -7L, 3 to 11L), updated.objectiveBoolCoeffs)
        assertEquals(mapOf(0 to 7L, 2 to 9L), context.objectiveBoolCoeffs)
    }

    @Test
    fun `objective entries require matching key and value types`() {
        val context = PresolveContext.of(LinearObjective(boolWeights = longArrayOf(0, 7)))
        val entries: Set<Map.Entry<*, *>> = context.objectiveBoolCoeffs.entries

        for (other in listOf(mapOf(1 to 7.5), mapOf(1 to null), mapOf("1" to 7L))) {
            assertFalse(other.entries.single() in entries)
        }
    }
}
