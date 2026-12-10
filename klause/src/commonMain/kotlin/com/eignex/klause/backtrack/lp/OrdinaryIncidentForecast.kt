package com.eignex.klause.backtrack.lp

import com.eignex.klause.bound.LinearSplitBoxProjection
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor

internal class OrdinaryIncidentForecast {
    class Opportunity(
        val ordinary: SearchDecision,
        val deferred: SearchDecision,
        val cutoff: Double,
        val firstFloor: Long,
        val secondFloor: Long,
    )

    private class Pending(val opportunity: Opportunity, val owner: LpExactState, val stamp: Int)

    private var pending: Pending? = null

    fun clear() {
        pending = null
    }

    @Suppress("LongParameterList")
    fun observe(
        variable: VarRef,
        point: Double,
        alternatives: List<SearchDecision>,
        session: PropagationSession,
        objective: LinearObjective,
        cutoff: Double,
        owner: LpExactState,
        stamp: Int,
        current: () -> Boolean,
    ) {
        clear()
        if (!cutoff.isFinite() || abs(cutoff) >= DOUBLE_INTEGER_LIMIT || !current() ||
            !matchesSplit(variable, point, alternatives)
        ) return
        val projection = LinearSplitBoxProjection(session, objective)
        val ordinary = alternatives[0]
        val deferred = alternatives[1]
        val target = ceil(cutoff).toLong()
        val cancelled = { !current() }
        val firstFloor = projection.floor(ordinary, cancelled) ?: return
        if (firstFloor < target) return
        val secondFloor = projection.floor(deferred, cancelled) ?: return
        if (secondFloor >= target || !current()) return
        pending = Pending(Opportunity(ordinary, deferred, cutoff, firstFloor, secondFloor), owner, stamp)
    }

    fun commit(decision: SearchDecision, stamp: Int, owner: LpExactState?, current: () -> Boolean): Opportunity? {
        val candidate = pending ?: return null
        clear()
        if (decision !== candidate.opportunity.ordinary || stamp != candidate.stamp ||
            owner !== candidate.owner || !current()
        ) return null
        return candidate.opportunity
    }

    private fun matchesSplit(variable: VarRef, point: Double, alternatives: List<SearchDecision>): Boolean {
        if (alternatives.size != 2 || !point.isFinite() || abs(point) >= DOUBLE_INTEGER_LIMIT) return false
        val lower = floor(point)
        val fraction = point - lower
        if (fraction <= FRACTION_TOLERANCE || fraction >= 1.0 - FRACTION_TOLERANCE) return false
        val down: SearchDecision
        val up: SearchDecision
        when (variable) {
            is VarRef.Bool -> {
                if (lower != 0.0) return false
                down = SearchDecision.Bool(Lit.make(variable.varId, false))
                up = SearchDecision.Bool(Lit.make(variable.varId, true))
            }
            is VarRef.IntVar -> {
                down = SearchDecision.IntAtMost(variable.varId, lower.toLong())
                up = SearchDecision.IntAtLeast(variable.varId, lower.toLong() + 1L)
            }
        }
        return (alternatives[0] == down && alternatives[1] == up) ||
            (alternatives[0] == up && alternatives[1] == down)
    }

    private fun LinearSplitBoxProjection.floor(decision: SearchDecision, cancelled: () -> Boolean): Long? =
        when (decision) {
            is SearchDecision.IntAtMost -> floor(decision.variable, false, true, decision.upper, cancelled)
            is SearchDecision.IntAtLeast -> floor(decision.variable, false, false, decision.lower, cancelled)
            is SearchDecision.Bool -> {
                val positive = Lit.isPositive(decision.literal)
                floor(Lit.variable(decision.literal), true, !positive, if (positive) 1L else 0L, cancelled)
            }
            else -> null
        }
}

private const val FRACTION_TOLERANCE = 1e-6
private const val DOUBLE_INTEGER_LIMIT = 9_007_199_254_740_992.0
