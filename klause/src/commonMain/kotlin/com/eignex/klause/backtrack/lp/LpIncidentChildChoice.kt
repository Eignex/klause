package com.eignex.klause.backtrack.lp

import com.eignex.klause.bound.LinearSplitBoxProjection
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import kotlin.math.abs
import kotlin.math.ceil

internal class LpIncidentChildChoice(
    private val applyAdvice: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
) {
    private class Nomination(val decision: SearchDecision, val state: LpExactState, val stamp: Int)

    private var nomination: Nomination? = null
    private var retired = false
    val acceptsPoint: Boolean get() = !retired

    fun clear() {
        nomination = null
    }

    fun retire() {
        retired = true
        clear()
    }

    @Suppress("LongParameterList")
    fun order(
        session: PropagationSession,
        objective: LinearObjective,
        alternatives: List<SearchDecision>,
        cutoff: Double,
        state: LpExactState,
        stamp: Int,
        current: () -> Boolean,
    ): List<SearchDecision> {
        clear()
        if (!cutoff.isFinite() || abs(cutoff) >= MAX_EXACT_DOUBLE_INTEGER || !current()) return alternatives
        val projection = LinearSplitBoxProjection(session, objective, charge)
        val target = ceil(cutoff).toLong()
        val cancelled = { !current() }
        val first = alternatives[0]
        val second = alternatives[1]
        observe("INCIDENT_CHILD_ORDER_CHECK")
        val firstFloor = projection.floor(first, cancelled) ?: return alternatives
        if (firstFloor < target) return alternatives
        val secondFloor = projection.floor(second, cancelled) ?: return alternatives
        if (secondFloor >= target) return alternatives
        charge(2L)
        if (!current()) return alternatives
        observe("INCIDENT_CHILD_ORDER_PROPOSED")
        retired = true
        nomination = Nomination(if (applyAdvice) second else first, state, stamp)
        return if (applyAdvice) alternatives.asReversed() else alternatives
    }

    fun commit(decision: SearchDecision, stamp: Int, state: () -> LpExactState?, current: () -> Boolean) {
        val expected = nomination ?: return
        clear()
        charge(1L)
        if (decision !== expected.decision || stamp != expected.stamp ||
            state() !== expected.state || !current()
        ) return
        observe(if (applyAdvice) "INCIDENT_CHILD_ORDER_COMMITTED" else "INCIDENT_CHILD_ORDER_WITHHELD")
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

internal const val MAX_EXACT_DOUBLE_INTEGER = 9_007_199_254_740_992.0
