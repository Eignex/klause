package com.eignex.klause.bound

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.rows.linearRowActivity
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import kotlin.math.abs

@InternalKlauseApi
fun linearLowerBound(obj: LinearObjective, session: PropagationSession): Long = try {
    val sp = session.problem
    val ni = minOf(sp.numIntVars, obj.intCoefficientValues.size)
    linearRowActivity(
        ni, addExact(obj.constant, boolLowerBoundPart(obj, session)), maximum = false,
        coefficient = { obj.intCoefficientValues[it] },
        bound = { index, upper ->
            val domain = session.intDomain(index)
            if (upper) domain.max else domain.min
        },
    ) { total, coefficient, endpoint ->
        addExact(total, mulExact(coefficient, endpoint))
    }
} catch (_: CheckedLongOverflowException) {
    // A wrapped accumulation could overshoot the incumbent and prune wrongly; no bound is the
    // sound fallback.
    Long.MIN_VALUE
}

// Once installed at the root the trail maintains this sum incrementally, avoiding an O(numBoolVars)
// rescan per node. The rescan path throws on overflow so the caller falls back to no bound.
private fun boolLowerBoundPart(obj: LinearObjective, session: PropagationSession): Long {
    if (session.installObjectiveBoolBound(obj.boolWeightValues)) return session.objectiveBoolLowerBound()
    var sum = 0L
    val nb = minOf(session.problem.numBoolVars, obj.boolWeightValues.size)
    for (b in 0 until nb) {
        val w = obj.boolWeightValues[b]
        val v = session.boolValue(b)
        sum = addExact(
            sum,
            when {
                v == true -> w
                v == false -> 0L
                w < 0L -> w
                else -> 0L
            },
        )
    }
    return sum
}

@InternalKlauseApi
fun linearBoundDominates(objective: LinearObjective, session: PropagationSession, cutoff: Double): Boolean {
    if (cutoff.isNaN() || cutoff == Double.POSITIVE_INFINITY) return false
    if (cutoff == Double.NEGATIVE_INFINITY) return true
    if (abs(cutoff) < MAX_EXACT_INTEGER_DOUBLE) {
        val lower = linearLowerBound(objective, session)
        return lower != Long.MIN_VALUE && lower >= cutoff
    }
    return linearBoundDominates(objective, session, checkNotNull(BigFraction.ofDouble(cutoff)))
}

@InternalKlauseApi
fun linearBoundDominates(
    objective: LinearObjective,
    session: PropagationSession,
    cutoff: BigFraction,
): Boolean {
    if (session.problem.numBoolVars == 0 && objective.boolWeightValues.isEmpty()) {
        val compact = linearLowerBound(objective, session)
        if (compact != Long.MIN_VALUE) return BigFraction.ofLong(compact) >= cutoff
    }
    var lower = BigFraction.ofLong(objective.constant)
    for (b in 0 until minOf(session.problem.numBoolVars, objective.boolWeightValues.size)) {
        val weight = objective.boolWeightValues[b]
        val value = session.boolValue(b)
        if (value == true || (value == null && weight < 0L)) {
            lower += BigFraction.ofLong(weight)
        }
    }
    val integerTerms = minOf(session.problem.numIntVars, objective.intCoefficientValues.size)
    val activity = linearRowActivity(
        integerTerms, lower, maximum = false,
        coefficient = { objective.intCoefficientValues[it] },
        bound = { index, upper ->
            val domain = session.intDomain(index)
            if (upper) domain.max else domain.min
        },
    ) { total, coefficient, endpoint ->
        total + BigFraction.ofLong(coefficient) * BigFraction.ofLong(endpoint)
    }
    return activity >= cutoff
}
