package com.eignex.klause.bnb

import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.bigIntOf
import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class BnbTreeJvmTest {
    private fun allocatedBytes(block: () -> Unit): Long? {
        val bean = ManagementFactory.getThreadMXBean() as? ThreadMXBean ?: return null
        if (!bean.isThreadAllocatedMemorySupported) return null
        if (!bean.isThreadAllocatedMemoryEnabled) bean.isThreadAllocatedMemoryEnabled = true
        val thread = Thread.currentThread().threadId()
        val before = bean.getThreadAllocatedBytes(thread)
        block()
        return bean.getThreadAllocatedBytes(thread) - before
    }

    private fun increasingFraction(i: Int): BigFraction {
        val base = bigIntOf(1L) shl 64
        val num = base + bigIntOf(i.toLong())
        val den = num + bigIntOf(1L)
        return BigFraction.of(num, den)
    }

    private fun exactNode(id: Long, exact: BigFraction) = BnbNode(
        id = id,
        parent = null,
        depth = 1,
        boundChanges = emptyList(),
        localRows = emptyList(),
        dualBound = exact.toDouble(),
        exactDualBound = exact,
        warmBasis = null,
        branchColumn = -1,
        branchUpper = false,
        branchFraction = Double.NaN,
        parentLpObjective = exact.toDouble(),
        estimate = exact.toDouble(),
    )

    @Test
    fun `draining open nodes with distinct increasing exact bounds avoids quadratic frontier scans`() {
        val warmup = BnbTree()
        for (i in 0 until 16) {
            val f = increasingFraction(i)
            warmup.push(exactNode(i.toLong() + 1L, f))
        }
        while (!warmup.isEmpty) {
            warmup.refreshDualBound()
            warmup.popBestBound()
        }

        val n = 1_000
        val bounds = Array(n) { increasingFraction(it) }
        val tree = BnbTree()
        for (i in 0 until n) {
            tree.push(exactNode(i.toLong() + 1L, bounds[i]))
        }

        var refreshBytes = 0L
        var observedUpdates = 0
        for (i in 0 until n) {
            val bytes = allocatedBytes {
                if (tree.refreshDualBound()) observedUpdates++
            } ?: return
            refreshBytes += bytes
            assertEquals(bounds[i], tree.globalExactDualBound)
            tree.popBestBound()
        }

        assertEquals(n, observedUpdates)
        assertTrue(
            refreshBytes < 2_000_000L,
            "expected O(1) exact dual refresh per node without scanning the frontier, allocated $refreshBytes bytes",
        )
    }
}
