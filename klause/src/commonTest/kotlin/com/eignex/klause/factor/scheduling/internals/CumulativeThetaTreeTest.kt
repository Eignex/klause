package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CumulativeThetaTreeTest {
    @Test
    fun `reactivation should overwrite the prior contribution`() {
        val t = CumulativeThetaTree(n = 2, capacity = 1)
        t.activate(0, est = 0, taskEnergy = 100L)
        t.activate(0, est = 10, taskEnergy = 1L)
        t.activate(1, est = 20, taskEnergy = 1L)
        assertEquals(21L, t.envOfTheta())
    }

    @Test
    fun `negative envelopes below sentinel should win over empty subtrees and stay active`() {
        val t = CumulativeThetaTree(n = 2, capacity = 1)
        t.activate(0, est = -5_000_000_000_000_000_000L, taskEnergy = 1L)

        assertTrue(t.isActive(0))
        assertFalse(t.isActive(1))
        assertEquals(-4_999_999_999_999_999_999L, t.envOfTheta())
        assertEquals(-4_999_999_999_999_999_999L, t.envIfActivated(0, -5_000_000_000_000_000_000L, 1L))

        t.deactivate(0)
        t.activate(1, est = CumulativeThetaTree.NO_ENV, taskEnergy = 0L)
        assertTrue(t.isActive(1))
        assertEquals(CumulativeThetaTree.NO_ENV, t.envOfTheta())
        t.deactivate(1)
        assertFalse(t.isActive(1))
    }

    @Test
    fun `unordered task activations and hypothetical queries should compute exact envelopes`() {
        val t = CumulativeThetaTree(n = 2, capacity = 1)
        t.activate(0, est = 10L, taskEnergy = 1L)
        assertEquals(11L, t.envIfActivated(1, est = 0L, taskEnergy = 1L))
        assertFalse(t.isActive(1))

        t.activate(1, est = 0L, taskEnergy = 1L)
        assertEquals(11L, t.envOfTheta())

        // Reactivating a task past another's start time should keep both queries exact.
        assertEquals(21L, t.envIfActivated(1, est = 20L, taskEnergy = 1L))
        assertEquals(11L, t.envOfTheta())
        t.activate(1, est = 20L, taskEnergy = 1L)
        assertEquals(21L, t.envOfTheta())
    }
}
