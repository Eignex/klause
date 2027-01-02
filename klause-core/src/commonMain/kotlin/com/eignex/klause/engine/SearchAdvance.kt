package com.eignex.klause.engine

import com.eignex.klause.InternalKlauseApi
import kotlin.time.ComparableTimeMark

// The part of the solve's limits an SMT session may spend before its script is lowered. Within 20 s, that turn settles
// about 70 % of the SMT scripts that are settled at all, and a session seldom shows that it is about to.
@InternalKlauseApi
const val LEADING_SEARCH_SHARE: Double = 0.1

// What a search the source brings itself gets of a run while another worker can use the lane, its opening turn and its
// turns beside the lowering included. It is owed this much until there is a solution and never gets more, unless the
// best solution is its own. Of 1005 SMT scripts over numbers and words, 20 s each, this share settled 20 and 15 on two
// seeds that a ceiling of 0.02 left open and lost 7 and 9. On the first seed 0.5 settled 22 and lost 13. Integer
// products lose by it, since another engine settles those and needs the time.
@InternalKlauseApi
const val CONTINUED_SEARCH_SHARE: Double = 0.3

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

    // The same search after it went on to [nanos] and [work].
    fun extendedTo(nanos: Long, work: Long): SearchAdvance = SearchAdvance(nanos, work, began)
}
