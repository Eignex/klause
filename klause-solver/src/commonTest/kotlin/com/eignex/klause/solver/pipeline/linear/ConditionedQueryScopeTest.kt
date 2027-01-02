package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.meta.alns.NeighborhoodCondition
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class ConditionedQueryScopeTest {
    private val free = NeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())

    @Test
    fun `a condition should capture caller buffers before nested queries`() {
        val pins = mutableMapOf(0 to true)
        val bounds = mutableMapOf(0 to BigFraction.ONE)
        val scope = ConditionedQueryScope(ExecutionControl.Never)

        scope.withCondition(NeighborhoodCondition(pins, bounds, emptyMap()), ExecutionControl.Never) { outer ->
            pins[0] = false
            bounds.clear()
            scope.withCondition(
                NeighborhoodCondition(emptyMap(), emptyMap(), mapOf(0 to BigFraction.ONE)),
                ExecutionControl.Never,
            ) { nested ->
                assertEquals(2, nested.size)
                assertEquals(true, nested.first().bools[0])
                assertEquals(BigFraction.ONE, nested.first().lower[0])
            }
            assertEquals(1, outer.size)
        }
    }

    @Test
    fun `a failed query should retract its conditions and invocation stop`() {
        val scope = ConditionedQueryScope(ExecutionControl.Never)
        val condition = NeighborhoodCondition(mapOf(0 to true), emptyMap(), emptyMap())
        assertFailsWith<IllegalArgumentException> {
            scope.withCondition(condition, ExecutionControl { true }) {
                assertTrue(scope.stop())
                throw IllegalArgumentException("query failed")
            }
        }

        scope.withCondition(free, ExecutionControl.Never) {
            assertEquals(1, it.size)
            assertTrue(it.single().bools.isEmpty())
            assertFalse(scope.stop())
        }
    }
}
