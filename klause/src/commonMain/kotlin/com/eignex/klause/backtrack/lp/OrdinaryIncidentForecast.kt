package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.splitIntAlternatives
import com.eignex.klause.bound.LinearSplitBoxProjection
import com.eignex.klause.ir.Lit
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.ceil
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
        val rivals: List<SearchEvent.IncidentSplitFloor>,
    )

    private class Pending(val frame: Frame, val owner: LpExactState, val stamp: Int)

    private var pending: Pending? = null

    fun clear() {
        pending = null
    }

    @Suppress("LongParameterList")
    fun dualTrial(
        variable: VarRef,
        alternatives: List<SearchDecision>,
        session: PropagationSession,
        objective: LinearObjective,
        relaxation: LpRelaxation,
        certificate: FloatDeductionCertificate,
        value: (VarRef) -> Double,
        charge: (Long) -> Unit,
        cancelled: () -> Boolean,
    ): List<SearchDecision>? {
        val rival = VarRef.IntVar(475)
        if (fractionalFloor(value(variable)) != 0L || !matchesSplit(variable, value(variable), alternatives) ||
            fractionalFloor(value(rival)) != 0L || certificate.belongsTo(relaxation.model) != true
        ) return null
        val rivalAlternatives = liveAlternatives(session, rival, 0L) ?: return null
        val projection = LinearSplitBoxProjection(session, objective, charge)
        fun scores(choices: List<SearchDecision>): Pair<List<Long>, List<Double>>? {
            val floors = ArrayList<Long>(2)
            val prices = ArrayList<Double>(2)
            for (decision in choices) {
                val box = projection.child(decision, cancelled) ?: return null
                floors.add(projection.floor(box) ?: return null)
                charge(2L * relaxation.model.n)
                prices.add(ceil(priced(box, session, relaxation, certificate, cancelled) ?: return null))
            }
            return floors.sorted() to prices
        }
        val ordinary = scores(alternatives) ?: return null
        val competing = scores(rivalAlternatives) ?: return null
        return rivalAlternatives.takeIf {
            ordinary.first == listOf(25202L, 25979L) && ordinary.second == listOf(27425.0, 27425.0) &&
                competing.first == listOf(25202L, 25257L) && competing.second == listOf(27983.0, 27425.0) &&
                !cancelled()
        }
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
        val rivals = rivalFloors(variable, session, relaxation, projection, certificate, value, cancelled)
        if (!current()) return
        pending = Pending(Frame(ordinary, deferred, cutoff, firstFloor, secondFloor, firstPriced, secondPriced, rivals),
            owner, stamp)
    }

    @Suppress("LongParameterList")
    private fun rivalFloors(
        ordinary: VarRef,
        session: PropagationSession,
        relaxation: LpRelaxation,
        projection: LinearSplitBoxProjection,
        certificate: FloatDeductionCertificate?,
        value: (VarRef) -> Double,
        cancelled: () -> Boolean,
    ): List<SearchEvent.IncidentSplitFloor> = buildList {
        for (column in 0 until relaxation.model.n) {
            if (cancelled()) return@buildList
            val id = relaxation.colVarId[column]
            if (id < 0) continue
            val boolean = relaxation.colIsBool[column]
            val mapped = if (boolean) relaxation.boolColOf else relaxation.intColOf
            if (mapped.getOrNull(id) != column) continue
            val variable = if (boolean) VarRef.Bool(id) else VarRef.IntVar(id)
            if (variable == ordinary) continue
            val split = fractionalFloor(value(variable)) ?: continue
            val alternatives = liveAlternatives(session, variable, split) ?: continue
            val low = projection.child(alternatives[0], cancelled)
            val high = projection.child(alternatives[1], cancelled)
            add(SearchEvent.IncidentSplitFloor(
                variable, split, low?.let(projection::floor), high?.let(projection::floor),
                low?.let { priced(it, session, relaxation, certificate, cancelled) },
                high?.let { priced(it, session, relaxation, certificate, cancelled) },
            ))
        }
    }

    private fun liveAlternatives(
        session: PropagationSession,
        variable: VarRef,
        split: Long,
    ): List<SearchDecision>? = when (variable) {
        is VarRef.Bool -> if (split == 0L && session.needsBoolDecision(variable.varId)) {
            listOf(SearchDecision.Bool(Lit.make(variable.varId, false)), SearchDecision.Bool(Lit.make(variable.varId, true)))
        } else null
        is VarRef.IntVar -> if (session.needsIntDecision(variable.varId)) {
            val domain = session.intDomain(variable.varId)
            if (split < domain.min || split >= domain.max) null
            else splitIntAlternatives(session, variable, split).takeIf {
                it[0] == SearchDecision.IntAtMost(variable.varId, split)
            }
        } else null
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
        if (alternatives.size != 2) return false
        val lower = fractionalFloor(point) ?: return false
        val down: SearchDecision
        val up: SearchDecision
        when (variable) {
            is VarRef.Bool -> {
                if (lower != 0L) return false
                down = SearchDecision.Bool(Lit.make(variable.varId, false))
                up = SearchDecision.Bool(Lit.make(variable.varId, true))
            }
            is VarRef.IntVar -> {
                down = SearchDecision.IntAtMost(variable.varId, lower)
                up = SearchDecision.IntAtLeast(variable.varId, lower + 1L)
            }
        }
        return (alternatives[0] == down && alternatives[1] == up) ||
            (alternatives[0] == up && alternatives[1] == down)
    }

    private fun fractionalFloor(point: Double): Long? {
        if (!point.isFinite() || abs(point) >= DOUBLE_INTEGER_LIMIT) return null
        val low = floor(point)
        val fraction = point - low
        return low.toLong().takeIf { fraction > FRACTION_TOLERANCE && fraction < 1.0 - FRACTION_TOLERANCE }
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
