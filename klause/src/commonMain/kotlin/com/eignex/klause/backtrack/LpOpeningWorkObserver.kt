package com.eignex.klause.backtrack

internal interface LpOpeningWorkObserver {
    fun onPrimalBoundary(before: Boolean, paid: Long, lp: Long, cp: Long, roundingPending: Boolean, bound: Double?)
}
