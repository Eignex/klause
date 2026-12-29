package com.eignex.klause.factor.scheduling

import kotlin.test.Test
import kotlin.test.assertContentEquals
import kotlin.test.assertEquals
import kotlin.test.assertNull

class CumulativeScopeTest {
    @Test
    fun `three task roles should compact when their combined count wraps`() {
        for (tasks in listOf(715_827_883, 1_431_655_766)) {
            assertNull(cumulativeScopeSize(tasks, tasks, tasks, capacityVar = -1))
        }
    }

    @Test
    fun `capacity should use the last available array slot`() {
        val tasks = 1_073_741_819

        val size = cumulativeScopeSize(tasks, tasks, 0, capacityVar = 0)

        assertEquals(Int.MAX_VALUE - 8, size)
    }

    @Test
    fun `a scope at the signed integer limit should compact before allocation`() {
        val tasks = Int.MAX_VALUE / 3

        assertNull(cumulativeScopeSize(tasks, tasks, tasks, capacityVar = 0))
    }

    @Test
    fun `compact scope should keep the first occurrence of every role variable`() {
        val high = Int.MAX_VALUE - 1
        val factor = Cumulative(
            intArrayOf(high, 3, high), longArrayOf(2, 2, 2), longArrayOf(1, 1, 1), 4,
            durationVars = intArrayOf(3, 5, 5),
            resourceVars = intArrayOf(5, 65_534, high),
            capacityVar = 0,
        )

        val scope = factor.distinctIntScope()

        assertContentEquals(intArrayOf(high, 3, 5, 65_534, 0), scope)
    }

    @Test
    fun `representable scopes should retain all occurrences in role order`() {
        val shared = intArrayOf(4, 1, 4)
        val factor = Cumulative(
            shared, longArrayOf(2, 2, 2), longArrayOf(1, 1, 1), 4,
            durationVars = shared, resourceVars = shared, capacityVar = 4,
        )

        assertContentEquals(intArrayOf(4, 1, 4, 4, 1, 4, 4, 1, 4, 4), factor.variables.spanInts)
    }
}
