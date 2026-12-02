package com.eignex.klause.lp.bounding

// Cheap retained solves can consume the numerical credit without leaving time for native search.
internal class LpComponentOfferBudget {
    private var offers = LpEffortLadder.DEFAULT_WARMUP
    private var checks = 0

    val available: Boolean get() = offers > 0

    fun observeCheck() {
        if (offers == LpEffortLadder.DEFAULT_WARMUP) return
        if (++checks == CHECKS_PER_OFFER) {
            checks = 0
            offers++
        }
    }

    fun claim(): Boolean {
        if (!available) return false
        offers--
        return true
    }

    private companion object {
        const val CHECKS_PER_OFFER = 256
    }
}
