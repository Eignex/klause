package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.bounding.LpNumericalChildCutoff
import com.eignex.klause.lp.engine.LpNumericalDirectionalBounds
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import kotlin.math.abs
import kotlin.math.floor

internal class LpNumericalChildCutoffs(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
) {
    private class Side(
        val decision: SearchDecision,
        val parentTrail: List<SearchDecision>,
        val bound: LpNumericalChildCutoff,
    )

    private val cutoffs = ArrayList<Side>()
    private var attempted: Side? = null
    var current: LpNumericalChildCutoff? = null
        private set

    private var point: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var objective = Double.NaN
    private var objectiveNoise = Double.NaN
    private var attempts = 0
    private var work = 0L

    fun beginNode(bound: Double) {
        clearPoint()
        cutoff = bound
    }

    fun clearPoint() {
        point = null
    }

    fun record(relaxation: LpRelaxation, objective: Double) {
        val full = objective + relaxation.objectiveConstant.toDouble()
        if (!full.isFinite() || !cutoff.isFinite() || full >= cutoff) return
        point = relaxation
        this.objective = objective
        objectiveNoise = (abs(objective) + abs(full) + abs(cutoff) + 1.0) * OBJECTIVE_ROUNDING
    }

    fun attempt(decision: SearchDecision, session: SearchSession) {
        current = null
        attempted = cutoffs.firstOrNull { it.decision === decision }?.takeIf { side ->
            if (session.decisionLevel != side.parentTrail.size) {
                false
            } else {
                val trail = session.decisionPrefix(0)
                trail.indices.all { trail[it] === side.parentTrail[it] }
            }
        }
        if (attempted != null) report("SIDE_ATTEMPTED")
    }

    fun enterChild(session: SearchSession) {
        val side = attempted
        if (side != null && session.decisionLevel == side.parentTrail.size + 1 &&
            session.decisionPrefix(side.parentTrail.size).singleOrNull() === side.decision
        ) {
            if (current == null) report("SIDE_ENTERED")
            current = side.bound
        } else {
            current = null
        }
    }

    fun checkChildBound() {
        if (current != null) report("SIDE_FLOAT_BOUND")
    }

    fun finishChild(outcome: String) {
        if (current == null) return
        report("SIDE_" + outcome)
        attempted?.let(cutoffs::remove)
        attempted = null
        current = null
    }

    fun capture(
        engine: LpEngine, search: SearchSession, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
    ) {
        val relaxation = point ?: return
        if (variable !is VarRef.IntVar || alternatives.size != 2 || attempts >= MAX_ATTEMPTS ||
            !value.isFinite() || engine.params.cancellation() || !engine.ownsNumericalBranchPoint(relaxation.model)
        ) return
        val floor = floor(value)
        val fraction = value - floor
        if (!(fraction > FRACTION_TOLERANCE && fraction < 1.0 - FRACTION_TOLERANCE)) return
        val endpoint = floor.toLong()
        val down = SearchDecision.IntAtMost(variable.varId, endpoint)
        val up = SearchDecision.IntAtLeast(variable.varId, endpoint + 1L)
        if (!(alternatives[0] == down && alternatives[1] == up || alternatives[0] == up && alternatives[1] == down)) {
            return
        }
        val column = relaxation.intColOf[variable.varId]
        if (column < 0) return
        val localCutoff = cutoff - relaxation.objectiveConstant.toDouble()
        val requiredGain = (localCutoff - objective - objectiveNoise).coerceAtLeast(0.0)
        if (!requiredGain.isFinite()) return
        val earned = ((engine.totalSolveWork() - work) / WORK_SHARE - work).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
        if (allowance < MIN_WORK) return
        attempts++
        val started = work
        val checked = engine.checkNumericalBranch(relaxation.model, column, endpoint, allowance, requiredGain) { metrics ->
            work += metrics.work
            metrics.decline?.let { report(it.name) }
            if (metrics.completed > 0) report("CHECKED_CHILD")
        } ?: return
        retain(engine, relaxation, column, endpoint, checked, localCutoff, alternatives, search,
            allowance - (work - started))
    }

    private fun retain(
        engine: LpEngine, point: LpRelaxation, column: Int, endpoint: Long,
        checked: LpNumericalDirectionalBounds, localCutoff: Double,
        alternatives: List<SearchDecision>, search: SearchSession, remaining: Long,
    ) {
        if (maxOf(checked.down, checked.up) - localCutoff <= objectiveNoise) return
        val quote = 4L + search.decisionLevel
        if (quote > remaining || quote > engine.numericalBranchProbeAllowance()) return
        engine.noteNodeOverhead(quote)
        work += quote
        val trail = search.decisionPrefix(0)
        for (decision in alternatives) {
            val upper = decision is SearchDecision.IntAtMost
            val bound = if (upper) checked.down else checked.up
            if (bound - localCutoff <= objectiveNoise) continue
            val cutoff = LpNumericalChildCutoff(
                point, column, upper, if (upper) endpoint else endpoint + 1L, bound, apply,
            ) { outcome -> report("SIDE_" + outcome) }
            cutoffs.add(Side(decision, trail, cutoff))
            report(if (decision === alternatives[0]) "FIRST_RETAINED" else "SECOND_RETAINED")
        }
    }

    private fun report(stage: String) = observe("NUMERICAL_CUTOFF_" + stage)

    private companion object {
        const val FRACTION_TOLERANCE = 1e-6
        const val OBJECTIVE_ROUNDING = 1e-12
        const val WORK_SHARE = 32L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
        const val MAX_ATTEMPTS = 4
    }
}
