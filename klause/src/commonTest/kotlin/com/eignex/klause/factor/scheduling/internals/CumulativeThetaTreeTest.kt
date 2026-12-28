package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CumulativeThetaTreeTest {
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

    @Test
    fun `constructor rejects negative and oversized task counts`() {
        val invalidCounts = intArrayOf(
            Int.MIN_VALUE,
            -1,
            (1 shl 29) + 1,
            1 shl 30,
            (1 shl 30) + 1,
            Int.MAX_VALUE,
        )
        for (n in invalidCounts) {
            assertFailsWith<IllegalArgumentException> { CumulativeThetaTree(n = n, capacity = 1L) }
        }
    }

    @Test
    fun `empty single and non power of two trees compute exact envelopes`() {
        val empty = CumulativeThetaTree(n = 0, capacity = 1L)
        assertEquals(CumulativeThetaTree.NO_ENV, empty.envOfTheta())
        assertFalse(empty.isActive(0))

        val single = CumulativeThetaTree(n = 1, capacity = 3L)
        single.activate(0, est = 4L, taskEnergy = 5L)
        assertEquals(17L, single.envOfTheta())
        assertEquals(20L, single.envIfActivated(0, est = 5L, taskEnergy = 5L))

        val three = CumulativeThetaTree(n = 3, capacity = 2L)
        three.activate(0, est = 0L, taskEnergy = 3L)
        three.activate(1, est = 3L, taskEnergy = 7L)
        three.activate(2, est = 5L, taskEnergy = 2L)
        assertEquals(15L, three.envOfTheta())
    }
}
