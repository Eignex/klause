package com.eignex.klause.lp.bounding

import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.times

// Cheap retained solves can consume the numerical credit without leaving time for native search.
internal class LpComponentOfferBudget(private val onDeferredWindow: (Long) -> Unit = {}) {
    private var offers = LpEffortLadder.DEFAULT_WARMUP
    private var checks = 0
    private var ordinaryFunding = false
    private var started = false
    private var session: Any? = null
    private var nativeWorkMark = 0L
    private var fundedChecks = 0L
    private var fundedWork = 0L
    private var fundedWindowClosed = false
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
        if (offers > 0 || !sameSession) clearDeferredWindow()
        if (offers > 0 && started && sameSession && !fundedWindowClosed) {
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

    fun resetNativeObservation() {
        session = null
        clearDeferredWindow()
    }

    private fun clearDeferredWindow() {
        observedDeferral = false
        deferredChecks = 0
        deferredWork = 0L
    }

    private fun observeDeferredWork(work: Long): Boolean {
        if (fundedChecks == 0L) return false
        fundedWindowClosed = true
        deferredWork = saturatedAdd(deferredWork, work)
        if (++deferredChecks < LpEffortLadder.DEFAULT_WARMUP) return false
        onDeferredWindow(deferredWork)
        val exceedsBaseline = deferredWork > RESTORATION_WORK_PER_CHECK * deferredChecks &&
            bigIntOf(deferredWork) * bigIntOf(fundedChecks) > bigIntOf(fundedWork) * bigIntOf(2L * deferredChecks)
        deferredChecks = 0
        deferredWork = 0L
        return exceedsBaseline
    }

    fun claim(): Boolean {
        if (!available) return false
        started = true
        if (!ordinaryFunding) offers--
        return true
    }

    private companion object {
        const val CHECKS_PER_OFFER = 256
        const val RESTORATION_WORK_PER_CHECK = 8_000L
    }
}
