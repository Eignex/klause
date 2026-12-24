package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class MandatoryProfileTest {
    @Test
    fun `adjacent tasks should exchange capacity without a transient overload`() {
        val profile = MandatoryProfile()
        profile.addTask(5, 5, 3, 3)
        profile.addTask(-2, -2, 7, 2)

        assertTrue(profile.build(3))
        assertEquals(2L, profile.maxLevelOver(-2, 5))
        assertEquals(3L, profile.maxLevelOver(5, 8))
    }

    @Test
    fun `a smaller pass after overload should ignore every previous event and segment`() {
        val scratch = SchedulingScratch()
        val first = scratch.profile(12)
        for (i in 11 downTo 0) first.addTask(i.toLong(), i.toLong(), 3, 1)
        assertFalse(first.build(2))
        assertEquals(2L, first.overloadTime)

        val next = scratch.profile(1)
        next.addTask(20, 20, 5, 1)

        assertTrue(next.build(1))
        assertEquals(0L, next.maxLevelOver(0, 14))
        assertEquals(1L, next.maxLevelOver(20, 25))
    }
}
