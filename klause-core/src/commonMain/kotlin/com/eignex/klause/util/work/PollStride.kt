package com.eignex.klause.util.work

import com.eignex.klause.InternalKlauseApi

// Spaces out clock and cancellation reads in a metered hot loop. A check is due on the first call and again once
// `calls` calls or `units` charged work units have passed, whichever comes first, so the latency of a stop stays
// bounded by the work between checks while most calls skip the read.
@InternalKlauseApi
class PollStride(private val calls: Int = POLL_STRIDE_CALLS, private val units: Long = POLL_STRIDE_UNITS) {
    private var callsLeft = 0
    private var unitsLeft = 0L

    // Consume only unit calls for which due() would return false. Leave the next poll to the caller.
    fun takeBeforePoll(limit: Int): Int {
        if (limit <= 0 || callsLeft <= 1 || unitsLeft <= 1L) return 0
        val count = minOf(minOf(limit, callsLeft - 1).toLong(), unitsLeft - 1L).toInt()
        callsLeft -= count
        unitsLeft -= count
        return count
    }

    fun due(work: Long = 1L): Boolean {
        callsLeft--
        unitsLeft -= work
        if (callsLeft > 0 && unitsLeft > 0L) return false
        callsLeft = calls
        unitsLeft = units
        return true
    }
}
