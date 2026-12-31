package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import kotlin.time.ComparableTimeMark

// The part of the solve's limits an SMT session may spend before its script is lowered. Within 20 s, that turn settles
// about 70 % of the SMT scripts that are settled at all, and a session seldom shows that it is about to.
@InternalKlauseApi
const val LEADING_SEARCH_SHARE: Double = 0.1

// What a search spent before the portfolio it joins was built, while nothing else of the solve ran.
@InternalKlauseApi
class SearchAdvance(
    val nanos: Long,
    // In the units of the portfolio.
    val work: Long,
    private val began: ComparableTimeMark,
) {
    // The time since the search began, which includes building the portfolio.
    fun elapsedNanos(): Long = began.elapsedNow().inWholeNanoseconds
}
