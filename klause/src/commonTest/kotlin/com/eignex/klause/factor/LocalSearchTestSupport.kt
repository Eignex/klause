package com.eignex.klause.factor

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.Move
import kotlin.test.assertEquals

// Sets the leading integer columns to [ints] and grades every factor there. Other columns keep their values.
internal fun LocalSearchState.startAt(vararg ints: Long) {
    for ((variable, value) in ints.withIndex()) assignment.setInt(variable, value)
    recompute()
}

// Applies [move] and checks both its predicted delta and the maintained cost against a full regrade.
internal fun LocalSearchState.assertGrades(move: Move, message: String? = null) {
    val before = cost
    val predicted = netDelta(move)
    apply(move)
    val committed = cost
    recompute()
    assertEquals(cost - before, predicted, message)
    assertEquals(cost, committed, message)
}

// Moves real column 0 to [target] and checks the predicted delta and the one factor 0 applies against a full regrade.
internal fun LocalSearchState.assertRealSetGrades(target: Double) {
    val before = cost
    val old = assignment.realValue(0)
    val predicted = netDelta(Move.RealSet(0, target))
    assignment.setReal(0, target)
    val applied = factors[0].applyRealSet(this, 0, 0, old)
    recompute()
    assertEquals(cost - before, predicted)
    assertEquals(predicted, applied.toLong())
}

// Applies [move] and checks that it was predicted to remove, and does remove, the whole cost [before] it.
internal fun LocalSearchState.assertClears(move: Move, before: Long) {
    val predicted = netDelta(move)
    apply(move)
    assertEquals(-before, predicted)
    assertEquals(0L, cost)
}
