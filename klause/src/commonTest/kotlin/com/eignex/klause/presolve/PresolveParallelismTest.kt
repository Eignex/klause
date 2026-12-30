package com.eignex.klause.presolve

import com.eignex.klause.util.ExecutionControl
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertNotNull
import kotlin.test.assertNull
import kotlin.test.assertTrue

class PresolveParallelismTest {
    @Test
    fun `parallel lanes share the nested slice and return results in submission order`() {
        val budget = PresolveBudget(1000)
        val outer = budget.slice(400)
        val inner = outer or budget.slice(200)
        val results = budget.withPresolveLanes(3) {
            assertNotNull(budget.parallelism).run { team ->
                team.map(team.width, inner) { index, local ->
                    val child = assertNotNull(local.presolveBudget())
                    assertNull(child.parallelism)
                    local.charge(child.remaining())
                    assertTrue(local())
                    index
                }
            }
        }
        assertEquals(listOf(0, 1, 2), results)
        assertTrue(inner())
        assertFalse(outer())
        assertNull(budget.parallelism)
    }

    @Test
    fun `completed work survives a worker failure and the phase releases its lanes`() {
        val budget = PresolveBudget(1000)
        val slice = budget.slice(200)
        assertFailsWith<IllegalStateException> {
            budget.withPresolveLanes(2) {
                assertNotNull(budget.parallelism).run { team ->
                    team.map(2, slice) { index, local ->
                        if (index == 0) {
                            local.charge(50)
                            error("failed lane")
                        }
                    }
                }
            }
        }
        assertTrue(budget.spent() > 0)
        assertNull(budget.parallelism)
        assertFalse(slice())
    }

    @Test
    fun `the next batch observes an external stop without exhausting its slice`() {
        var cancelled = false
        val budget = PresolveBudget(1000)
        val control = budget.orSpent(ExecutionControl { cancelled })
        PresolveParallelism(2).run { team ->
            assertTrue(team.map(2, control) { _, stop -> !stop() }.all { it })
            cancelled = true
            assertTrue(team.map(2, control) { _, stop -> stop() }.all { it })
        }
        assertTrue(budget.remaining() > 0)
    }
}
