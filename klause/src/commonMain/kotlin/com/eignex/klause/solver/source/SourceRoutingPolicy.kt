package com.eignex.klause.solver.source

import com.eignex.klause.ir.Problem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.stoppedAfter
import com.eignex.util.numbers.bigIntOf
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.times
import com.eignex.util.numbers.unaryMinus

internal fun Problem.requiresExactObjectiveRoute(objective: LinearObjective?, stop: ExecutionControl): Boolean {
    if (objective == null) return false
    for (coefficient in objective.realCoefficientValues) {
        if (stop.stoppedAfter()) return false
        if (coefficient != 0.0) return false
    }
    for (weight in objective.boolWeightValues) {
        if (stop.stoppedAfter()) return false
        if (weight != 0L) return false
    }
    var lower = bigIntOf(objective.constant)
    var upper = lower
    for (variable in objective.intCoefficientValues.indices) {
        if (stop.stoppedAfter()) return false
        val coefficient = objective.intCoefficientValues[variable]
        if (coefficient == 0L) continue
        val lo = intBounds.lowerAsBigInteger(variable) ?: return true
        val hi = intBounds.upperAsBigInteger(variable) ?: return true
        val exactCoefficient = bigIntOf(coefficient)
        lower += exactCoefficient * if (coefficient > 0) lo else hi
        upper += exactCoefficient * if (coefficient > 0) hi else lo
    }
    val limit = bigIntOf(MAX_EXACT_INTEGER)
    return lower < -limit || upper > limit
}
