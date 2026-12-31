package com.eignex.klause.localsearch.factor.global.internals

import com.eignex.klause.ir.Lit
import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.OptionalPresence.isPresentInAssignment

internal inline fun LocalSearchState.countPresentOccurrences(
    vars: IntArray,
    presents: IntArray,
    intVar: Int,
    visit: () -> Unit = {},
): Int {
    var count = 0
    for (i in vars.indices) {
        visit()
        if (vars[i] == intVar && isPresentInAssignment(presents, i, this)) count++
    }
    return count
}

// Scoring sees the old assignment. Applying the same flip sees the new one.
internal inline fun LocalSearchState.forEachPresenceChange(
    vars: IntArray,
    presents: IntArray,
    boolVar: Int,
    applying: Boolean,
    visit: () -> Unit = {},
    change: (value: Long, delta: Int) -> Unit,
) {
    for (i in presents.indices) {
        visit()
        if (Lit.variable(presents[i]) != boolVar) continue
        val added = isPresentInAssignment(presents, i, this) == applying
        change(assignment.intValue(vars[i]), if (added) 1 else -1)
    }
}
