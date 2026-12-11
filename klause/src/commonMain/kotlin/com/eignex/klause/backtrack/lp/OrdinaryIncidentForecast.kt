package com.eignex.klause.backtrack.lp

import com.eignex.klause.bound.LinearSplitBoxProjection
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextDown

internal class OrdinaryIncidentForecast {
    class Frame(
        val ordinary: SearchDecision,
        val deferred: SearchDecision,
        val cutoff: Double,
        val firstFloor: Long?,
        val secondFloor: Long?,
        val firstPriced: Double?,
        val secondPriced: Double?,
        val farkas: OrdinaryFarkasCensus.Reading?,
    )

    private class Pending(val frame: Frame, val owner: LpExactState, val stamp: Int)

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
        relaxation: LpRelaxation,
        certificate: FloatDeductionCertificate?,
        farkasCensus: OrdinaryFarkasCensus?,
        value: (VarRef) -> Double,
        current: () -> Boolean,
    ) {
        clear()
        if (!cutoff.isFinite() || abs(cutoff) >= DOUBLE_INTEGER_LIMIT || !current() ||
            !matchesSplit(variable, point, alternatives)
        ) return
        val projection = LinearSplitBoxProjection(session, objective)
        val ordinary = alternatives[0]
        val deferred = alternatives[1]
        val cancelled = { !current() }
        val firstBox = projection.child(ordinary, cancelled)
        val secondBox = projection.child(deferred, cancelled)
        val firstFloor = firstBox?.let(projection::floor)
        val secondFloor = secondBox?.let(projection::floor)
        val firstPriced = firstBox?.let { priced(it, session, relaxation, certificate, cancelled) }
        val secondPriced = secondBox?.let { priced(it, session, relaxation, certificate, cancelled) }
        val farkas = farkasCensus?.inspect(variable, point, relaxation, session, value, cancelled)
        if (!current()) return
        pending = Pending(Frame(ordinary, deferred, cutoff, firstFloor, secondFloor, firstPriced, secondPriced, farkas),
            owner, stamp)
    }

    private fun priced(
        box: LinearSplitBoxProjection.Box,
        session: PropagationSession,
        relaxation: LpRelaxation,
        certificate: FloatDeductionCertificate?,
        cancelled: () -> Boolean,
    ): Double? {
        if (certificate?.belongsTo(relaxation.model) != true) return null
        val constant = relaxation.objectiveConstant.toDouble()
        if (abs(constant) >= DOUBLE_INTEGER_LIMIT) return null
        val size = relaxation.model.n
        val lower = DoubleArray(size)
        val upper = DoubleArray(size)
        for (i in 0 until size) {
            if (cancelled()) return null
            val id = relaxation.colVarId[i]
            if (id < 0) return null
            val index = if (relaxation.colIsBool[i]) id else session.problem.numBoolVars + id
            if (index !in box.lower.indices) return null
            lower[i] = box.lower[index].toDouble()
            upper[i] = box.upper[index].toDouble()
            if (abs(lower[i]) >= DOUBLE_INTEGER_LIMIT || abs(upper[i]) >= DOUBLE_INTEGER_LIMIT) return null
        }
        val bound = certificate.projectedBoxBound(lower, upper, cancelled) ?: return null
        return (bound + constant).nextDown().takeIf { it.isFinite() }
    }

    fun commit(decision: SearchDecision, stamp: Int, owner: LpExactState?, current: () -> Boolean): Frame? {
        val candidate = pending ?: return null
        clear()
        if (decision !== candidate.frame.ordinary || stamp != candidate.stamp ||
            owner !== candidate.owner || !current()
        ) return null
        return candidate.frame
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

    private fun LinearSplitBoxProjection.child(decision: SearchDecision, cancelled: () -> Boolean):
        LinearSplitBoxProjection.Box? =
        when (decision) {
            is SearchDecision.IntAtMost -> child(decision.variable, false, true, decision.upper, cancelled)
            is SearchDecision.IntAtLeast -> child(decision.variable, false, false, decision.lower, cancelled)
            is SearchDecision.Bool -> {
                val positive = Lit.isPositive(decision.literal)
                child(Lit.variable(decision.literal), true, !positive, if (positive) 1L else 0L, cancelled)
            }
            else -> null
        }
}

private const val FRACTION_TOLERANCE = 1e-6
private const val DOUBLE_INTEGER_LIMIT = 9_007_199_254_740_992.0
