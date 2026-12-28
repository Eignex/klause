package com.eignex.klause.factor

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.predictAndApply
import com.eignex.klause.solution.Move
import kotlin.test.assertEquals

// Applies [move] and checks both its predicted delta and the maintained cost against a full regrade.
internal fun LocalSearchState.assertGrades(move: Move, message: String? = null) {
    val before = cost
    val predicted = predictAndApply(move)
    val committed = cost
    recompute()
    assertEquals(cost - before, predicted, message)
    assertEquals(cost, committed, message)
}

// Moves real column 0 to [target] and checks the predicted delta and the one factor 0 applies against a full regrade.
internal fun LocalSearchState.assertRealSetGrades(target: Double) {
    val before = cost
    val old = assignment.realValue(0)
    val degree = factors[0].violationDegree(this, 0)
    val predicted = netDelta(Move.RealSet(0, target))
    assignment.setReal(0, target)
    factors[0].applyRealSet(this, 0, 0, old)
    val applied = factors[0].violationDegree(this, 0) - degree
    recompute()
    assertEquals(cost - before, predicted)
    assertEquals(predicted, applied.toLong())
}

// Applies [move] and checks that it was predicted to remove, and does remove, the whole cost [before] it.
internal fun LocalSearchState.assertClears(move: Move, before: Long) {
    val predicted = predictAndApply(move)
    assertEquals(-before, predicted)
    assertEquals(0L, cost)
}
