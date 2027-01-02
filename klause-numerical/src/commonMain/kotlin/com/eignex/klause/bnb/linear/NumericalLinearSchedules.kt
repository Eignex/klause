package com.eignex.klause.bnb.linear

import com.eignex.klause.bnb.BnbTuning

// Every eligible node counts toward the cut cadence, even where separation is unconditional.
internal class BnbNodeCutSchedule(private val tuning: BnbTuning) {
    private var opportunities: Long = 0L

    private fun isDepthEligible(depth: Int): Boolean =
        depth > 0 && depth <= tuning.nodeCutMaxDepth && tuning.nodeCutMaxCuts > 0

    fun shouldSeparate(depth: Int): Boolean {
        if (!isDepthEligible(depth)) return false
        val opportunity = opportunities++
        return depth <= tuning.nodeCutFullDepth || (opportunity % tuning.nodeCutCadence) == 0L
    }
}

// Only deeper nodes count toward the rounding cadence.
internal class BnbDepthCadence(
    private val fullDepth: Int,
    private val cadence: Long,
) {
    private var attempts: Long = 0L

    fun shouldRun(depth: Int): Boolean = depth <= fullDepth || attempts++ % cadence == 0L
}
