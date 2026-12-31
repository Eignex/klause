package com.eignex.klause.factor

import com.eignex.klause.localsearch.LocalSearchState
import com.eignex.klause.localsearch.predictAndApply
import com.eignex.klause.solution.Move
import kotlin.test.assertEquals

internal fun LocalSearchState.assertGrades(move: Move, message: String? = null) {
    val before = cost
    val predicted = predictAndApply(move)
    val committed = cost
    recompute()
    assertEquals(cost - before, predicted, message)
    assertEquals(cost, committed, message)
}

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

internal fun LocalSearchState.assertClears(move: Move, before: Long) {
    val predicted = predictAndApply(move)
    assertEquals(-before, predicted)
    assertEquals(0L, cost)
}
