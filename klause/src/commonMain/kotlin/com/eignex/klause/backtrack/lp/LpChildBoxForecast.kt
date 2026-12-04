package com.eignex.klause.backtrack.lp

import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.addExact
import com.eignex.util.numbers.mulExact
import com.eignex.util.numbers.subExact
import kotlin.math.abs
import kotlin.math.ceil

internal fun forecastChildBox(
    session: PropagationSession,
    objective: LinearObjective,
    parentFloor: Long,
    cutoff: Double,
    decision: SearchDecision,
): Boolean? {
    if (!cutoff.isFinite() || abs(cutoff) >= EXACT_LONG_DOUBLE) return null
    val projected = projectChildBox(session, objective, parentFloor, decision) ?: return null
    return projected >= ceil(cutoff).toLong()
}

internal fun projectChildBox(
    session: PropagationSession,
    objective: LinearObjective,
    parentFloor: Long,
    decision: SearchDecision,
): Long? {
    // The parent floor can precede tightening. The delta from the current domain only raises that lower bound
    // by the additional cost forced by the branch.
    return try {
        val increment = objective.branchBoxIncrease(session, decision) ?: return null
        addExact(parentFloor, increment)
    } catch (_: CheckedLongOverflowException) {
        null
    }
}

private fun LinearObjective.branchBoxIncrease(session: PropagationSession, decision: SearchDecision): Long? =
    when (decision) {
        is SearchDecision.Bool -> {
            val id = decision.literal ushr 1
            if (session.boolValue(id) != null) null else {
                val weight = boolWeightValues.getOrElse(id) { 0L }
                val term = if (decision.literal and 1 == 0) weight else 0L
                subExact(term, minOf(0L, weight))
            }
        }
        is SearchDecision.IntAtMost -> {
            val domain = session.intDomain(decision.variable)
            val coefficient = intCoefficientValues.getOrElse(decision.variable) { 0L }
            when {
                decision.upper < domain.min -> null
                coefficient >= 0L -> 0L
                else -> mulExact(coefficient, subExact(minOf(domain.max, decision.upper), domain.max))
            }
        }
        is SearchDecision.IntAtLeast -> {
            val domain = session.intDomain(decision.variable)
            val coefficient = intCoefficientValues.getOrElse(decision.variable) { 0L }
            when {
                decision.lower > domain.max -> null
                coefficient <= 0L -> 0L
                else -> mulExact(coefficient, subExact(maxOf(domain.min, decision.lower), domain.min))
            }
        }
        else -> null
    }

internal const val EXACT_LONG_DOUBLE = 9_007_199_254_740_992.0
