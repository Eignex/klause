package com.eignex.klause.backtrack

import com.eignex.klause.solver.result.LpPhaseStats

internal interface LpOpeningWorkObserver {
    fun onPrimalBoundary(
        before: Boolean, paid: Long, lp: Long, cp: Long, roundingPending: Boolean,
        continuedBound: Double?, measuredBound: Double?, phases: Map<String, LpPhaseStats>,
    )
}
