package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl

internal class LpCheckedDirectionalHistory(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
) {
    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var expected: VarRef? = null

    fun beginNode(depth: Int, bound: Double) {
        cutoff = bound
        expected = null
        point = null
        history.beginNode(depth)
    }

    fun record(relaxation: LpRelaxation, bound: Double) {
        if (relaxation.model.exactState == null || !bound.isFinite() || !cutoff.isFinite()) return
        charge(4L)
        val previous = scope
        if (previous == null || !compatible(previous, relaxation)) {
            history.clear(report = previous != null)
            scope = relaxation
            scopeCutoff = cutoff
        }
        point = relaxation
        history.record(bound)
    }

    private fun compatible(previous: LpRelaxation, next: LpRelaxation): Boolean {
        val a = previous.model.exactState ?: return false
        val b = next.model.exactState ?: return false
        if (a.baseModel !== b.baseModel || a.rows !== b.rows || a.model.objective !== b.model.objective ||
            previous.objectiveConstant != next.objectiveConstant || scopeCutoff != cutoff
        ) return false
        if (previous.colVarId !== next.colVarId) {
            charge(next.colVarId.size.toLong())
            if (!previous.colVarId.contentEquals(next.colVarId)) return false
        }
        if (previous.colIsBool === next.colIsBool) return true
        charge(next.colIsBool.size.toLong())
        return previous.colIsBool.contentEquals(next.colIsBool)
    }

    fun branch(variable: VarRef, value: Double) {
        if (scope != null) history.branch(variable, if (point != null) value else Double.NaN)
    }

    fun commit(decision: SearchDecision, depth: Int, cancelled: ExecutionControl) {
        if (scope == null) return
        history.commit(decision, depth)
        val variable = expected ?: return
        expected = null
        val committed = when (decision) {
            is SearchDecision.IntAtLeast -> VarRef.IntVar(decision.variable)
            is SearchDecision.IntAtMost -> VarRef.IntVar(decision.variable)
            is SearchDecision.IntEqual -> VarRef.IntVar(decision.variable)
            is SearchDecision.Bool -> VarRef.Bool(decision.literal ushr 1)
            is SearchDecision.Theory -> return
        }
        if (committed == variable && !cancelled()) report(if (apply) "COMMIT_CHANGED" else "COMMIT_WITHHELD")
    }

    fun pick(
        engine: LpEngine, session: PropagationSession, baseline: VarRef, value: (VarRef) -> Double,
    ): VarRef {
        val current = point ?: return baseline
        if (!history.hasReliableHistory) return baseline
        if (!engine.ownsCheckedBranchPoint(current.model)) {
            report("STALE_POINT")
            return baseline
        }
        report("RELIABLE_POINT")
        charge(1L)
        val ordinary = history.estimate(baseline, value(baseline))
        if (!ordinary.isFinite()) {
            report("BASELINE_UNRELIABLE")
            return baseline
        }
        var best = baseline
        var bestScore = ordinary
        history.forEachCandidate(current = { !engine.params.cancellation() }) { candidate ->
            if (candidate == baseline) return@forEachCandidate
            val open = when (candidate) {
                is VarRef.Bool -> session.needsBoolDecision(candidate.varId)
                is VarRef.IntVar -> session.needsIntDecision(candidate.varId)
            }
            if (!open) return@forEachCandidate
            val score = history.score(candidate, value(candidate))
            if (score > bestScore) {
                bestScore = score
                best = candidate
            }
        }
        if (best == baseline || engine.params.cancellation()) return baseline
        val result = if (apply) best else baseline
        expected = result
        report("PROPOSAL_CHANGED")
        return result
    }

    fun finishNode() = history.finishNode()

    fun infeasible() {
        point = null
        history.infeasible()
    }

    fun clear() {
        if (scope != null) history.clear()
        scope = null
        point = null
        expected = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)
}
