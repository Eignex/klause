package com.eignex.klause.lp.bounding

import com.eignex.util.numbers.saturatedAdd

// Cheap retained solves can consume the numerical credit without leaving time for native search.
internal class LpComponentOfferBudget {
    private var offers = LpEffortLadder.DEFAULT_WARMUP
    private var checks = 0
    private var ordinaryFunding = false
    private var started = false
    private var session: Any? = null
    private var nativeWorkMark = 0L
    private var fundedChecks = 0L
    private var fundedWork = 0L
    private var fundedRate: Long? = null
    private var observedDeferral = false
    private var deferredChecks = 0
    private var deferredWork = 0L

    val available: Boolean get() = ordinaryFunding || offers > 0

    fun observeCheck(currentSession: Any, nativeWork: Long): Boolean {
        if (ordinaryFunding) return false
        val sameSession = session === currentSession && nativeWork >= nativeWorkMark
        val work = if (sameSession) nativeWork - nativeWorkMark else 0L
        session = currentSession
        nativeWorkMark = nativeWork
        if (offers > 0 || !sameSession) {
            observedDeferral = false
            deferredChecks = 0
            deferredWork = 0L
        }
        if (offers > 0 && started && fundedRate == null) {
            fundedChecks = saturatedAdd(fundedChecks, 1L)
            fundedWork = saturatedAdd(fundedWork, work)
        } else if (observedDeferral && observeDeferredWork(work)) {
            ordinaryFunding = true
            session = null
            return true
        }
        if (offers == LpEffortLadder.DEFAULT_WARMUP) return false
        if (++checks == CHECKS_PER_OFFER) {
            checks = 0
            offers++
        }
        return false
    }

    fun observeDeferral() {
        observedDeferral = true
    }

    private fun observeDeferredWork(work: Long): Boolean {
        val baseline = fundedRate ?: (fundedWork / fundedChecks.coerceAtLeast(1L)).also { fundedRate = it }
        deferredWork = saturatedAdd(deferredWork, work)
        if (++deferredChecks < LpEffortLadder.DEFAULT_WARMUP) return false
        val increase = deferredWork / deferredChecks - baseline
        deferredChecks = 0
        deferredWork = 0L
        return increase > baseline.coerceAtLeast(1L)
    }

    fun claim(): Boolean {
        if (!available) return false
        started = true
        if (!ordinaryFunding) offers--
        return true
    }

    private companion object {
        const val CHECKS_PER_OFFER = 256
    }
}
