package com.eignex.klause.bnb

import com.eignex.util.numbers.BigFraction
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFalse
import kotlin.test.assertNull
import kotlin.test.assertTrue

class BnbTreeTest {
    private fun node(
        id: Long,
        bound: Double,
        exactBound: BigFraction?,
        estimate: Double = bound,
    ) = BnbNode(
        id = id,
        parent = null,
        depth = 1,
        boundChanges = emptyList(),
        localRows = emptyList(),
        dualBound = bound,
        exactDualBound = exactBound,
        warmBasis = null,
        branchColumn = -1,
        branchUpper = false,
        branchFraction = Double.NaN,
        parentLpObjective = bound,
        estimate = estimate,
    )

    @Test
    fun `refreshDualBound tracks exact minimum across tied doubles during pop prune and raise`() {
        val base = 9_007_199_254_740_992L
        val d = base.toDouble()
        val f0 = BigFraction.ofLong(base)
        val f1 = BigFraction.ofLong(base + 1L)
        val f2 = BigFraction.ofLong(base + 2L)
        val f3 = BigFraction.ofLong(base + 3L)

        val tree = BnbTree()
        // Lower estimate places f2 at primary heap root while f0 is the true exact minimum.
        tree.push(node(id = 1L, bound = d, exactBound = f2, estimate = d - 10.0))
        tree.push(node(id = 2L, bound = d, exactBound = f0, estimate = d + 10.0))
        tree.push(node(id = 3L, bound = d, exactBound = f1, estimate = d + 20.0))
        tree.push(node(id = 4L, bound = d, exactBound = f3, estimate = d + 30.0))

        assertTrue(tree.refreshDualBound())
        assertEquals(f0, tree.globalExactDualBound)

        assertEquals(1L, tree.popBestBound()?.id)
        assertFalse(tree.refreshDualBound())
        assertEquals(f0, tree.globalExactDualBound)

        assertEquals(2L, tree.popBestBound()?.id)
        assertTrue(tree.refreshDualBound())
        assertEquals(f1, tree.globalExactDualBound)

        // Prune the current exact minimum (id=3) and verify the remaining node (id=4) becomes the minimum.
        assertEquals(1, tree.pruneWhere(predicate = { it.id == 3L }))
        assertTrue(tree.refreshDualBound())
        assertEquals(f3, tree.globalExactDualBound)

        // Push a non-exact node; exact dual bound cannot advance until raiseOpenDualBounds supplies an exact floor.
        tree.push(node(id = 5L, bound = d + 4.0, exactBound = null))
        val f5 = BigFraction.ofLong(base + 5L)
        assertTrue(tree.raiseOpenDualBounds(f5.toDouble(), f5))
        assertTrue(tree.refreshDualBound())
        assertEquals(f5, tree.globalExactDualBound)
    }

    @Test
    fun `refreshDualBound with mixed exact and non exact nodes waits until all open nodes are exact`() {
        val tree = BnbTree()
        tree.push(node(id = 1L, bound = 1.0, exactBound = null))
        tree.push(node(id = 2L, bound = 2.0, exactBound = BigFraction.ofLong(2L)))

        assertTrue(tree.refreshDualBound())
        assertEquals(1.0, tree.globalDualBound, 0.0)
        assertNull(tree.globalExactDualBound)

        assertEquals(1L, tree.popBestBound()?.id)
        assertTrue(tree.refreshDualBound())
        assertEquals(2.0, tree.globalDualBound, 0.0)
        assertEquals(BigFraction.ofLong(2L), tree.globalExactDualBound)
    }

    @Test
    fun `draining open nodes with increasing exact bounds advances globalExactDualBound monotonically`() {
        val tree = BnbTree()
        val n = 256
        for (i in 0 until n) {
            val exact = BigFraction.ofLong(i.toLong() + 1L)
            tree.push(node(id = i.toLong() + 1L, bound = exact.toDouble(), exactBound = exact))
        }

        for (i in 0 until n) {
            assertTrue(tree.refreshDualBound())
            assertEquals(BigFraction.ofLong(i.toLong() + 1L), tree.globalExactDualBound)
            assertEquals(i.toLong() + 1L, tree.popBestBound()?.id)
        }
        assertTrue(tree.isEmpty)
    }
}
