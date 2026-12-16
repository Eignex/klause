package com.eignex.klause.localsearch

import kotlin.test.Test
import kotlin.test.assertContentEquals

class ClauseViolationsTest {
    @Test
    fun `every occupied rank selects its clause after a removal`() {
        val violated = ClauseViolations(513)
        violated.update(512, true)
        violated.update(0, true)
        violated.update(260, true)
        violated.update(129, true)

        violated.update(129, false)
        val ranked = IntArray(violated.size) { violated.atRank(it) }

        assertContentEquals(intArrayOf(0, 260, 512), ranked)
    }
}
