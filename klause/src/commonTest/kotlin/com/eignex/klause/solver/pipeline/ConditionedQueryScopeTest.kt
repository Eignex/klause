package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.neighborhood.ExactNeighborhoodCondition
import com.eignex.klause.solver.pipeline.linear.ConditionedQueryScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue
import kotlin.time.Duration.Companion.seconds
import kotlin.time.TestTimeSource

class ConditionedQueryScopeTest {
    @Test
    fun `a condition should capture caller buffers before nested queries`() {
        val pins = mutableMapOf(0 to true)
        val bounds = mutableMapOf(0 to BigFraction.ONE)
        val scope = ConditionedQueryScope(ExecutionControl.Never)

        scope.withCondition(ExactNeighborhoodCondition(pins, bounds, emptyMap()), ExecutionControl.Never) { outer ->
            pins[0] = false
            bounds.clear()
            scope.withCondition(
                ExactNeighborhoodCondition(emptyMap(), emptyMap(), mapOf(0 to BigFraction.ONE)),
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
        val condition = ExactNeighborhoodCondition(mapOf(0 to true), emptyMap(), emptyMap())
        assertFailsWith<IllegalArgumentException> {
            scope.withCondition(condition, ExecutionControl { true }) {
                assertTrue(scope.stop())
                throw IllegalArgumentException("query failed")
            }
        }

        scope.withCondition(ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()), ExecutionControl.Never) {
            assertEquals(1, it.size)
            assertTrue(it.single().bools.isEmpty())
            assertFalse(scope.stop())
        }
    }

    @Test
    fun `an expired query deadline should retract before a sibling invocation`() {
        val clock = TestTimeSource()
        val scope = ConditionedQueryScope(ExecutionControl.until(clock.markNow() + 10.seconds))
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        val first = clock.markNow() + 2.seconds
        val sibling = clock.markNow() + 6.seconds

        scope.withCondition(condition, ExecutionControl.until(first)) {
            clock += 3.seconds
            assertTrue(scope.stop())
        }
        scope.withCondition(condition, ExecutionControl.until(sibling)) {
            assertFalse(scope.stop())
            assertEquals(sibling, scope.stop.deadline())
        }
    }

    @Test
    fun `a sibling deadline should not renew the containing deadline`() {
        val clock = TestTimeSource()
        val deadline = clock.markNow() + 2.seconds
        val scope = ConditionedQueryScope(ExecutionControl.until(deadline))
        val condition = ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap())
        clock += 3.seconds

        scope.withCondition(condition, ExecutionControl.until(clock.markNow() + 10.seconds)) {
            assertTrue(scope.stop())
            assertEquals(deadline, scope.stop.deadline())
        }
    }

    @Test
    fun `closing a query owner should stop native work and reject another query`() {
        val scope = ConditionedQueryScope(ExecutionControl.Never)

        scope.close()

        assertTrue(scope.stop())
        assertFailsWith<IllegalStateException> {
            scope.withCondition(ExactNeighborhoodCondition(emptyMap(), emptyMap(), emptyMap()),
                ExecutionControl.Never) {}
        }
    }
}
