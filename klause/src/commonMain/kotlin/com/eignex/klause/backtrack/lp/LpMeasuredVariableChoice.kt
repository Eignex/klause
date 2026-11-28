package com.eignex.klause.backtrack.lp

import com.eignex.klause.backtrack.LpMeasuredBranching
import com.eignex.klause.lp.bounding.LpHintSink
import com.eignex.klause.lp.engine.LpDirectionalGain
import com.eignex.klause.lp.engine.LpDirectionalProbeSolver
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.simplex.basis.saturatedAdd
import com.eignex.klause.solver.result.LpStatsSink
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.floor

internal class LpMeasuredVariableChoice(
    private val hints: LpHints,
    private val mode: LpMeasuredBranching,
    private val stats: LpStatsSink,
    private val chargeWork: (Long) -> Unit,
) : LpHintSink by hints {
    private data class Candidate(val variable: VarRef, val column: Int, val split: Long) {
        fun matches(decision: SearchDecision): Boolean = when (decision) {
            is SearchDecision.Bool -> variable is VarRef.Bool && (decision.literal ushr 1) == variable.varId
            is SearchDecision.IntAtMost -> variable is VarRef.IntVar && decision.variable == variable.varId &&
                decision.upper == split
            is SearchDecision.IntAtLeast -> variable is VarRef.IntVar && decision.variable == variable.varId &&
                decision.lower == split + 1L
            else -> false
        }
    }

    private var point: LpRelaxation? = null
    private var primal: DoubleArray? = null
    private var optimal = false
    private var selected: Candidate? = null
    private var branched = false
    private var checks = 0
    private var spent = 0L
    private val attempted = ArrayList<Pair<VarRef, VarRef>>()
    private val hasFunds: Boolean get() = checks < MAX_CHECKS && attempted.size < MAX_PROBES && spent < LIFETIME_WORK

    override fun record(relaxation: LpRelaxation, primal: DoubleArray, duals: DoubleArray) {
        hints.record(relaxation, primal, duals)
        clearPoint()
        if (!hasFunds || relaxation.model.exactState == null) return
        charge(2L)
        point = relaxation
        this.primal = primal
    }

    override fun recordObjective(relaxation: LpRelaxation, objective: Double) {
        hints.recordObjective(relaxation, objective)
        optimal = point === relaxation && objective.isFinite()
    }

    override fun recordInfeasible() {
        hints.recordInfeasible()
        clearPoint()
    }

    override fun clear() {
        hints.clear()
        clearPoint()
    }

    fun clearPoint() {
        point = null
        primal = null
        optimal = false
        selected = null
        branched = false
    }

    fun choose(
        session: PropagationSession,
        ordinary: VarRef,
        workOffer: Long,
        token: ExecutionControl,
        probe: LpDirectionalProbeSolver,
    ): VarRef {
        selected = null
        branched = false
        val relaxation = point ?: return ordinary
        val values = primal ?: return ordinary
        if (!optimal || !hasFunds || token()) return ordinary
        val column = when (ordinary) {
            is VarRef.Bool -> relaxation.boolColOf.getOrElse(ordinary.varId) { -1 }
            is VarRef.IntVar -> relaxation.intColOf.getOrElse(ordinary.varId) { -1 }
        }
        val baseline = candidate(ordinary, column, values, session) ?: return ordinary
        val columns = minOf(values.size, relaxation.model.n, relaxation.colVarId.size)
        val scanWork = 16L + columns * (12L + attempted.size * 2L)
        val allowance = minOf(workOffer, LIFETIME_WORK - spent, MAX_PROBE_WORK) - scanWork - CALLBACK_RESERVE
        if (allowance <= 0L) return ordinary
        checks++
        charge(scanWork)
        val challenger = challenger(session, relaxation, values, ordinary, columns, token) ?: return ordinary
        attempted.add(ordinary to challenger.variable)
        stats.observeDirectionalBranch("MEASURED_PROBE_ATTEMPT")
        var work = 0L
        var completed = 0
        val measured = probe.directionalGains(relaxation.model, intArrayOf(baseline.column, challenger.column),
            longArrayOf(baseline.split, challenger.split), allowance, token) { metrics ->
            val cost = saturatedAdd(metrics.work, CALLBACK_WORK)
            work = saturatedAdd(work, metrics.work)
            charge(cost)
            completed += metrics.completed
            stats.addDirectionalBranch("MEASURED_PROBE_PREPARATION_WORK", metrics.preparationWork)
            stats.addDirectionalBranch("MEASURED_PROBE_SOLVE_WORK", metrics.solveWork)
            stats.addDirectionalBranch("MEASURED_PROBE_CHILDREN", metrics.completed.toLong())
            metrics.decline?.let { stats.observeDirectionalBranch("MEASURED_PROBE_DECLINE_" + it.name) }
        }
        if (measured?.size != 2 || completed != 4 || work > allowance || token() || point !== relaxation) return ordinary
        stats.observeDirectionalBranch("MEASURED_PROBE_COMPLETE")
        val reference = measured[0].score()
        val alternative = measured[1].score()
        if (!(alternative - reference > maxOf(1e-7, alternative * 1e-6))) return ordinary
        stats.observeDirectionalBranch("MEASURED_VARIABLE_PREFERRED")
        val choice = if (mode == LpMeasuredBranching.APPLIED) challenger else baseline
        selected = choice
        return choice.variable
    }

    fun branch(variable: VarRef) {
        branched = selected?.variable == variable
        if (!branched) selected = null
    }

    fun commit(decision: SearchDecision, token: ExecutionControl) {
        val choice = selected ?: return
        selected = null
        charge(4L)
        if (branched && choice.matches(decision) && !token()) {
            stats.observeDirectionalBranch(if (mode == LpMeasuredBranching.APPLIED) "MEASURED_VARIABLE_COMMIT_CHANGED"
            else "MEASURED_VARIABLE_COMMIT_WITHHELD_CHANGED")
        }
    }

    private fun challenger(
        session: PropagationSession,
        relaxation: LpRelaxation,
        values: DoubleArray,
        ordinary: VarRef,
        columns: Int,
        token: ExecutionControl,
    ): Candidate? {
        var best: Candidate? = null
        var bestScore = 1e-9
        for (column in 0 until columns) {
            if (column % 64 == 0 && token()) return null
            val id = relaxation.colVarId[column]
            if (id < 0) continue
            val isBool = relaxation.colIsBool[column]
            val score = hints.branchScore(id, isBool)
            if (!(score > bestScore)) continue
            val variable = if (isBool) VarRef.Bool(id) else VarRef.IntVar(id)
            if (variable == ordinary || attempted.any { (a, b) ->
                    (a == ordinary && b == variable) || (a == variable && b == ordinary)
                }
            ) continue
            val candidate = candidate(variable, column, values, session) ?: continue
            best = candidate
            bestScore = score
        }
        return best
    }

    private fun candidate(
        variable: VarRef,
        column: Int,
        values: DoubleArray,
        session: PropagationSession,
    ): Candidate? {
        val value = values.getOrElse(column) { return null }
        val floor = floor(value)
        val fraction = value - floor
        if (!(fraction > 1e-6 && fraction < 1.0 - 1e-6)) return null
        val split = floor.toLong()
        val open = when (variable) {
            is VarRef.Bool -> split == 0L && session.needsBoolDecision(variable.varId)
            is VarRef.IntVar -> session.needsIntDecision(variable.varId) &&
                session.intDomain(variable.varId).let { split >= it.min && split < it.max }
        }
        return if (open) Candidate(variable, column, split) else null
    }

    private fun charge(work: Long) {
        spent = saturatedAdd(spent, work)
        chargeWork(work)
        stats.addDirectionalBranch("MEASURED_TOTAL_WORK", work)
    }

    private fun LpDirectionalGain.score(): Double {
        val weak = minOf(down, up)
        return weak + (maxOf(down, up) - weak) / 6.0
    }

    private companion object {
        const val MAX_CHECKS = 32
        const val MAX_PROBES = 8
        const val LIFETIME_WORK = 600_000L
        const val MAX_PROBE_WORK = 200_000L
        const val CALLBACK_WORK = 16L
        const val CALLBACK_RESERVE = 128L
    }
}
