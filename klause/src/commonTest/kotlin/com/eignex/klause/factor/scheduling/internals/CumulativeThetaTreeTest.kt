package com.eignex.klause.factor.scheduling.internals

import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertFalse
import kotlin.test.assertTrue

class CumulativeThetaTreeTest {
    @Test
    fun `a leaf below the long range loses to a representable envelope in either task order`() {
        for (early in 0..1) {
            val tree = CumulativeThetaTree(n = 2, capacity = 2)
            tree.activate(early, est = Long.MIN_VALUE / 2 - 2, taskEnergy = 1L)
            tree.activate(1 - early, est = 0L, taskEnergy = 1L)

            assertEquals(1L, tree.envOfTheta())
        }
    }

    @Test
    fun `a hypothetical leaf below the long range loses without changing the tree`() {
        for (early in 0..1) {
            val tree = CumulativeThetaTree(n = 2, capacity = 2)
            tree.activate(1 - early, est = 0L, taskEnergy = 1L)

            assertEquals(1L, tree.envIfActivated(early, est = Long.MIN_VALUE / 2 - 2, taskEnergy = 1L))
            assertFalse(tree.isActive(early))
            assertEquals(1L, tree.envOfTheta())
        }
    }

    @Test
    fun `a hypothetical replacement can restore a wide envelope to the long range`() {
        val tree = CumulativeThetaTree(n = 2, capacity = 2)
        val start = Long.MIN_VALUE / 2 - 2
        tree.activate(0, est = start, taskEnergy = 4L)
        tree.activate(1, est = 0L, taskEnergy = 1L)

        assertEquals(Long.MIN_VALUE + 1, tree.envIfActivated(1, est = start, taskEnergy = 1L))
        assertEquals(1L, tree.envOfTheta())
    }

    @Test
    fun `later energy can bring a leaf below the long range back into range`() {
        val tree = CumulativeThetaTree(n = 2, capacity = 2)
        val start = Long.MIN_VALUE / 2 - 2
        tree.activate(0, est = start, taskEnergy = 1L)

        assertEquals(Long.MIN_VALUE, tree.envOfTheta())
        assertEquals(Long.MIN_VALUE + 2, tree.envIfActivated(1, est = start, taskEnergy = 5L))
        tree.activate(1, est = start, taskEnergy = 5L)
        assertEquals(Long.MIN_VALUE + 2, tree.envOfTheta())
    }

    @Test
    fun `an overflowing combined envelope is clamped only until the excess task is removed`() {
        val tree = CumulativeThetaTree(n = 2, capacity = 1)
        tree.activate(0, est = 1L, taskEnergy = Long.MAX_VALUE - 1)

        assertEquals(Long.MAX_VALUE, tree.envIfActivated(1, est = 1L, taskEnergy = 1L))
        tree.activate(1, est = 1L, taskEnergy = 1L)
        assertEquals(Long.MAX_VALUE, tree.envOfTheta())
        tree.deactivate(0)
        assertEquals(2L, tree.envOfTheta())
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

    @Test
    fun `oversized task counts fail with illegal argument instead of overflowing backing arrays`() {
        for (n in intArrayOf((1 shl 29) + 1, (1 shl 30) + 1)) {
            assertFailsWith<IllegalArgumentException> { CumulativeThetaTree(n = n, capacity = 1L) }
        }
    }

    @Test
    fun `empty tree reports no envelope`() {
        val tree = CumulativeThetaTree(n = 0, capacity = 1L)

        assertEquals(CumulativeThetaTree.NO_ENV, tree.envOfTheta())
    }

    @Test
    fun `trees of power and non power of two sizes compute exact envelopes`() {
        val cases = listOf(
            Triple(3L, listOf(4L to 5L), 17L),
            Triple(2L, listOf(0L to 3L, 3L to 7L, 5L to 2L), 15L),
            Triple(2L, listOf(0L to 1L, 2L to 5L, 4L to 4L, 6L to 1L), 14L),
        )
        for ((capacity, tasks, expected) in cases) {
            val tree = CumulativeThetaTree(n = tasks.size, capacity = capacity)
            for ((id, task) in tasks.withIndex()) {
                tree.activate(id, est = task.first, taskEnergy = task.second)
            }
            assertEquals(expected, tree.envOfTheta())
        }
    }
}
