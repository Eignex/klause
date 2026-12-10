package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.LpNumericalDirectionalBounds
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.SearchSession
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.sqrt

internal class LpNumericalVariableChoice(
    private val applyAdvice: Boolean,
    private val observe: (String) -> Unit,
) {
    private class Split(val variable: Int, val column: Int, val endpoint: Long) {
        fun down() = SearchDecision.IntAtMost(variable, endpoint)
        fun up() = SearchDecision.IntAtLeast(variable, endpoint + 1L)
    }

    private class CommittedChild(val decision: SearchDecision, val depth: Int) {
        var entered = false
        var checked = false
    }

    private var committed: CommittedChild? = null
    private var point: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var localObjective = Double.NaN
    private var objectiveNoise = Double.NaN
    private var attempts = 0
    private var work = 0L
    private var expected: SearchDecision? = null

    fun beginNode(bound: Double) {
        clearPoint()
        cutoff = bound
    }

    fun clearPoint() {
        point = null
        expected = null
    }

    fun record(relaxation: LpRelaxation, objective: Double) {
        val full = objective + relaxation.objectiveConstant.toDouble()
        if (!full.isFinite() || !cutoff.isFinite() || full >= cutoff) return
        point = relaxation
        localObjective = objective
        objectiveNoise = (abs(objective) + abs(full) + abs(cutoff) + 1.0) * OBJECTIVE_ROUNDING
    }

    fun commit(decision: SearchDecision, depth: Int, cancelled: ExecutionControl) {
        val chosen = expected ?: return
        expected = null
        if (decision == chosen && point != null && !cancelled()) {
            committed = CommittedChild(decision, depth)
            report(if (applyAdvice) "COMMIT_CHANGED" else "COMMIT_WITHHELD_CHANGED")
        }
    }

    fun enterChild(session: SearchSession) {
        val child = committed ?: return
        if (session.decisionLevel != child.depth ||
            session.decisionPrefix(child.depth - 1).singleOrNull() !== child.decision
        ) {
            committed = null
            report("COMMITTED_CHILD_LEFT_SCOPE")
            return
        }
        if (!child.entered) report("COMMITTED_CHILD_ENTERED")
        child.entered = true
    }

    fun checkChildBound() {
        val child = committed ?: return
        if (!child.entered || child.checked) return
        child.checked = true
        report("COMMITTED_CHILD_FLOAT_BOUND")
    }

    fun finishChild(outcome: String) {
        if (committed?.entered != true) return
        report("COMMITTED_CHILD_" + outcome)
        committed = null
    }

    fun refine(
        engine: LpEngine,
        session: PropagationSession,
        variable: VarRef,
        alternatives: List<SearchDecision>,
        value: (Int) -> Double,
    ): List<SearchDecision> {
        val relaxation = point ?: return alternatives
        if (variable !is VarRef.IntVar || alternatives.size != 2 || attempts >= MAX_ATTEMPTS ||
            engine.params.cancellation() || !engine.ownsNumericalBranchPoint(relaxation.model)
        ) return alternatives
        val source = split(session, relaxation, variable.varId, value(variable.varId)) ?: return alternatives
        val downFirst = alternatives[0] == source.down() && alternatives[1] == source.up()
        val upFirst = alternatives[0] == source.up() && alternatives[1] == source.down()
        if (!downFirst && !upFirst) return alternatives
        val earned = ((engine.totalSolveWork() - work) / WORK_SHARE - work).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
        val scan = 4L * relaxation.colVarId.size
        if (allowance - scan < MIN_WORK) return alternatives

        work += scan
        engine.noteNodeOverhead(scan)
        val challenger = challenger(relaxation, session, variable.varId, value, engine.params.cancellation)
        if (challenger == null) {
            report("NO_CHALLENGER")
            return alternatives
        }
        attempts++
        val started = work
        val baseline = check(engine, relaxation, source, allowance - scan, "BASELINE") ?: return alternatives
        val remaining = allowance - scan - (work - started)
        if (remaining <= 0L) return alternatives
        val rival = check(engine, relaxation, challenger, remaining, "CHALLENGER") ?: return alternatives
        report("CHECKED_COMPARISON")
        val localCutoff = cutoff - relaxation.objectiveConstant.toDouble()
        if (maxOf(baseline.down, baseline.up) - localCutoff > objectiveNoise) report("BASELINE_CHECKED_CUTOFF")
        if (maxOf(rival.down, rival.up) - localCutoff > objectiveNoise) report("CHALLENGER_CHECKED_CUTOFF")
        if (!improves(baseline, rival) || engine.params.cancellation()) return alternatives
        val proposed = if (downFirst) listOf(challenger.down(), challenger.up())
        else listOf(challenger.up(), challenger.down())
        report("PROPOSAL_CHANGED")
        expected = if (applyAdvice) proposed[0] else alternatives[0]
        return if (applyAdvice) proposed else alternatives
    }

    private fun split(session: PropagationSession, relaxation: LpRelaxation, id: Int, value: Double): Split? {
        if (!session.needsIntDecision(id) || !value.isFinite()) return null
        val floor = floor(value)
        val fraction = value - floor
        if (!(fraction > FRACTION_TOLERANCE && fraction < 1.0 - FRACTION_TOLERANCE)) return null
        val endpoint = floor.toLong()
        val domain = session.intDomain(id)
        val column = relaxation.intColOf[id]
        return if (column < 0 || endpoint < domain.min || endpoint >= domain.max) null
        else Split(id, column, endpoint)
    }

    private fun challenger(
        relaxation: LpRelaxation,
        session: PropagationSession,
        source: Int,
        value: (Int) -> Double,
        cancellation: ExecutionControl,
    ): Split? {
        var best: Split? = null
        var bestFraction = FRACTION_TOLERANCE
        for ((column, id) in relaxation.colVarId.withIndex()) {
            if (column % 128 == 0 && cancellation()) return null
            if (id < 0 || id == source || relaxation.colIsBool[column]) continue
            val point = value(id)
            val fraction = point - floor(point)
            val score = minOf(fraction, 1.0 - fraction)
            if (score > bestFraction) {
                best = split(session, relaxation, id, point) ?: continue
                bestFraction = score
            }
        }
        return best
    }

    private fun check(engine: LpEngine, point: LpRelaxation, split: Split, allowance: Long, role: String) =
        engine.checkNumericalBranch(point.model, split.column, split.endpoint, allowance, 0.0) { metrics ->
            work += metrics.work
            metrics.decline?.let { report(role + "_" + it.name) }
            if (metrics.completed > 0) report(role + "_CHECKED_CHILD")
        }

    private fun improves(baseline: LpNumericalDirectionalBounds, rival: LpNumericalDirectionalBounds): Boolean {
        val baseLow = (minOf(baseline.down, baseline.up) - localObjective).coerceAtLeast(0.0)
        val baseHigh = (maxOf(baseline.down, baseline.up) - localObjective).coerceAtLeast(0.0)
        val rivalLow = minOf(rival.down, rival.up) - localObjective
        val rivalHigh = maxOf(rival.down, rival.up) - localObjective
        return rivalLow > baseLow + objectiveNoise &&
            sqrt(rivalLow) * sqrt(rivalHigh) > sqrt(baseLow) * sqrt(baseHigh) + objectiveNoise
    }

    private fun report(stage: String) = observe("NUMERICAL_VARIABLE_" + stage)

    private companion object {
        const val FRACTION_TOLERANCE = 1e-6
        const val OBJECTIVE_ROUNDING = 1e-12
        const val WORK_SHARE = 32L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
        const val MAX_ATTEMPTS = 4
    }
}
