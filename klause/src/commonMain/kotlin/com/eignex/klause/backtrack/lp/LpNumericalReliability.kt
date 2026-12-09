package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor

internal class LpNumericalReliability(
    applyAdvice: Boolean, observe: (String) -> Unit, private val charge: (Long) -> Unit,
) {
    private val observe: (String) -> Unit = { observe("NUMERICAL_RELIABILITY_" + it) }
    private val choice = LpPassiveVariableChoice(applyAdvice,
        { this.observe(it.removePrefix("PASSIVE_VARIABLE_")) }, charge)
    private var point: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var cutoffGap = Double.NaN
    private var parentObjective = Double.NaN
    private var objectiveNoise = Double.NaN
    private var attempts = 0
    private var work = 0L

    fun beginNode(bound: Double) {
        clearPoint()
        cutoff = bound
    }

    fun clearPoint() {
        point = null
        choice.clear()
    }

    fun record(relaxation: LpRelaxation, objective: Double) {
        val full = objective + relaxation.objectiveConstant.toDouble()
        val gap = cutoff - full
        if (!gap.isFinite() || gap <= 0.0) return
        point = relaxation
        cutoffGap = gap
        parentObjective = objective
        objectiveNoise = (abs(objective) + abs(full) + abs(cutoff) + 1.0) * OBJECTIVE_ROUNDING
    }

    fun branch(variable: VarRef, stamp: Int) = choice.branch(variable, stamp)

    fun commit(decision: SearchDecision, cancelled: ExecutionControl) =
        choice.commit(decision) { point != null && !cancelled() }

    fun select(
        engine: LpEngine,
        session: PropagationSession,
        baseline: VarRef,
        stamp: Int,
        value: (VarRef.IntVar) -> Double,
    ): VarRef {
        val relaxation = point ?: return baseline
        if (baseline !is VarRef.IntVar || attempts >= MAX_ATTEMPTS || engine.params.cancellation()) return baseline
        val earned = ((engine.totalSolveWork() - work) / WORK_SHARE - work).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
        if (allowance < MIN_WORK) return baseline
        if (!engine.ownsNumericalBranchPoint(relaxation.model)) {
            observe("BOUND_NO_SCOPED_POINT")
            return baseline
        }
        val reference = candidate(session, relaxation, baseline, value(baseline)) ?: return baseline
        val challenger = challenger(session, relaxation, reference, value, engine.params.cancellation)
            ?: return baseline
        if (engine.params.cancellation()) return baseline
        attempts++
        observe("BOUND_BATCH")
        val rival = engine.checkNumericalBranch(relaxation.model,
            challenger.column, challenger.split, allowance, cutoffGap) { metrics ->
            work += metrics.work
            metrics.decline?.let { observe("BOUND_" + it.name) }
            if (metrics.completed > 0) observe("BOUND_CHECKED_CHILD")
        } ?: return baseline
        observe("BOUND_CHECKED_PAIR")
        val down = rival.down - parentObjective
        val up = rival.up - parentObjective
        if (minOf(down, up) <= objectiveNoise || maxOf(down, up) - objectiveNoise < cutoffGap
        ) {
            observe("BOUND_MISSED_CUTOFF")
            return baseline
        }
        observe("BOUND_REACHED_CUTOFF")
        return choice.select(challenger.choice, reference.choice, stamp,
            fresh = { point === relaxation && !engine.params.cancellation() },
            reliable = { true })
    }

    private fun challenger(
        session: PropagationSession,
        relaxation: LpRelaxation,
        reference: Candidate,
        value: (VarRef.IntVar) -> Double,
        cancelled: ExecutionControl,
    ): Candidate? {
        var best: Candidate? = null
        var balance = 0.0
        for (id in relaxation.intColOf.indices) {
            if (id % 64 == 0 && cancelled()) return null
            charge(1L)
            if (id == reference.choice.variable.varId || relaxation.intColOf[id] < 0) continue
            val variable = VarRef.IntVar(id)
            val local = candidate(session, relaxation, variable, value(variable)) ?: continue
            val fraction = local.choice.point - local.split.toDouble()
            val distance = minOf(fraction, 1.0 - fraction)
            if (distance > balance) {
                best = local
                balance = distance
            }
        }
        return best
    }

    private class Candidate(val column: Int, val split: Long, val choice: LpPassiveVariableChoice.Candidate)

    private fun candidate(
        session: PropagationSession,
        relaxation: LpRelaxation,
        variable: VarRef.IntVar,
        point: Double,
    ): Candidate? {
        if (!point.isFinite() || !session.needsIntDecision(variable.varId)) return null
        val floor = floor(point)
        val fraction = point - floor
        if (fraction <= FRACTION_TOLERANCE || fraction >= 1.0 - FRACTION_TOLERANCE) return null
        val column = relaxation.intColOf[variable.varId]
        val split = floor.toLong()
        val domain = session.intDomain(variable.varId)
        if (column < 0 || split < domain.min || split >= domain.max) return null
        return Candidate(column, split, LpPassiveVariableChoice.Candidate(variable, point))
    }

    private companion object {
        const val FRACTION_TOLERANCE = 1e-6
        const val OBJECTIVE_ROUNDING = 1e-12
        const val WORK_SHARE = 32L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
        const val MAX_ATTEMPTS = 4
    }
}
