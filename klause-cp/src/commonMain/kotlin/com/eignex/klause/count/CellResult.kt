package com.eignex.klause.count

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.util.arrays.emptyIntArray

// count is the number of distinct projections observed, capped at cap + 1; capped means more than cap were found.
// complete means enumeration certified exhaustion; otherwise the count is only a lower bound. indeterminate marks a
// cell whose search exhausted with an undecided leaf rather than hitting a budget or cap. representatives holds one
// decoded sample per distinct projection, which UniGen draws from.
@InternalKlauseApi
data class CellResult(
    val count: Int,
    val capped: Boolean,
    val representatives: List<Sample>,
    val complete: Boolean,
    val indeterminate: Boolean = false,
)

internal fun Problem.allBoolVars(): IntArray = IntArray(numBoolVars) { it }

// Both sets null projects over every variable; a set given alone projects over its own kind only.
internal fun Problem.countedVars(boolSet: IntArray?, intSet: IntArray?): Pair<IntArray, IntArray> =
    if (boolSet == null && intSet == null) {
        allBoolVars() to IntArray(numIntVars) { it }
    } else {
        (boolSet?.distinct()?.toIntArray() ?: emptyIntArray()) to (intSet?.distinct()?.toIntArray() ?: emptyIntArray())
    }
