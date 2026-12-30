package com.eignex.klause.localsearch.factor.bool

import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.Term
import com.sun.management.ThreadMXBean
import java.lang.management.ManagementFactory
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

class ClauseInvariantJvmTest {
    private fun allocatedBytes(block: () -> Unit): Long? {
        val bean = ManagementFactory.getThreadMXBean() as? ThreadMXBean ?: return null
        if (!bean.isThreadAllocatedMemorySupported) return null
        if (!bean.isThreadAllocatedMemoryEnabled) bean.isThreadAllocatedMemoryEnabled = true
        val thread = Thread.currentThread().threadId()
        val before = bean.getThreadAllocatedBytes(thread)
        block()
        return bean.getThreadAllocatedBytes(thread) - before
    }

    @Test
    fun `scanning an unsorted clause as a linear row should sort once with bounded allocation`() {
        val warmup = Clause(IntArray(8) { Lit.make(7 - it, it % 2 == 0) })
        for (k in 0 until warmup.size) Term.lit(warmup.ref(k))

        val n = 2_000
        val clause = Clause(IntArray(n) { Lit.make(n - 1 - it, it % 2 == 0) })

        var firstCount = 0
        var firstIncreasing = true
        val firstScanBytes = allocatedBytes {
            var previous = -1
            for (k in 0 until clause.size) {
                val lit = Term.lit(clause.ref(k))
                if (lit <= previous) firstIncreasing = false
                previous = lit
                firstCount++
            }
        } ?: return

        var secondCount = 0
        var secondIncreasing = true
        val secondScanBytes = allocatedBytes {
            var previous = -1
            for (k in 0 until clause.size) {
                val lit = Term.lit(clause.ref(k))
                if (lit <= previous) secondIncreasing = false
                previous = lit
                secondCount++
            }
        } ?: return

        assertTrue(firstIncreasing)
        assertTrue(secondIncreasing)
        assertEquals(n, firstCount)
        assertEquals(n, secondCount)
        assertTrue(firstScanBytes < 131_072L, "expected single-sort allocation, saw $firstScanBytes bytes")
        assertTrue(secondScanBytes < 65_536L, "expected cached linear-row scan, saw $secondScanBytes bytes")
    }
}
