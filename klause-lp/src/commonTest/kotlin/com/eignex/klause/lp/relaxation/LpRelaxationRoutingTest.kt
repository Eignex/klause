package com.eignex.klause.lp.relaxation

import com.eignex.klause.ir.intdomain.RunsDomain
import com.eignex.klause.util.work.CONSTRUCTION_BATCH_SIZE
import kotlin.test.Test
import kotlin.test.assertEquals

class LpRelaxationRoutingTest {

    @Test
    fun `sparse arc heads should skip self loops and out of range values in domain order`() {
        val domain = RunsDomain(-1L, Long.MAX_VALUE, longArrayOf(-1, 1, 4, 5, Long.MAX_VALUE, Long.MAX_VALUE))
        val heads = mutableListOf<Int>()

        eachCandidateArcHead(domain, 1, 6, selfLoops = false) { heads.add(it) }

        assertEquals(listOf(0, 4, 5), heads)
    }

    @Test
    fun `arc counting should yield on rejected heads and finish the current successor before stopping at the cap`() {
        val batch = CONSTRUCTION_BATCH_SIZE
        val succ = IntArray(batch + 2) { it }
        val domain = RunsDomain(-batch.toLong(), 4L, longArrayOf(-batch.toLong(), -1, 3, 4))
        var count: Int? = null
        val planning = sequence<Unit> {
            count = prepareCandidateArcCount(succ, selfLoops = false, cap = 0) { domain }
        }.iterator()

        planning.next()
        assertEquals(null, count)
        while (planning.hasNext()) planning.next()

        assertEquals(2, count)
    }
}
