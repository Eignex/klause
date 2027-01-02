package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.solver.search.SearchContext
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchIntValue
import com.eignex.klause.solver.search.SourceBoundAtom
import com.eignex.klause.solver.search.SourceBoundTerm
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
fun lpIntegerBranch(
    variable: Int,
    value: BigFraction,
    context: SearchContext,
    registered: Boolean,
): List<SearchDecision>? {
    if (value.isInteger) return null
    if (registered) {
        return SourceBoundAtom.integerSplit(
            context,
            listOf(SourceBoundTerm(SearchIntValue(variable), BigFraction.ONE)),
            value,
        )?.alternatives()
    }
    val upper = value.ceilLongOrNull() ?: return null
    if (upper == Long.MIN_VALUE) return null
    return listOf(SearchDecision.IntAtMost(variable, upper - 1L), SearchDecision.IntAtLeast(variable, upper))
}
