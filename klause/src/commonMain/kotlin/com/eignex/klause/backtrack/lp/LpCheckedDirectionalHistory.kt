package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.LpNumericalDirectionalBounds
import com.eignex.klause.lp.engine.LpProbeDirections
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.floor

internal class LpCheckedDirectionalHistory(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
) {
    private class Target(
        val variable: VarRef, val column: Int, val value: Double, val fractionality: Double,
        val missing: LpProbeDirections?,
    )

    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var probeWork = 0L
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var expected: VarRef? = null
    private var expectedPoint = Double.NaN
    private var expectedCheckedReference = false

    fun beginNode(depth: Int, bound: Double) {
        cutoff = bound
        expected = null
        point = null
        optimalPoint = null
        history.beginNode(depth)
    }

    fun recordOptimum(relaxation: LpRelaxation) {
        optimalPoint = relaxation
    }

    fun record(relaxation: LpRelaxation, bound: Double) {
        val state = relaxation.model.exactState ?: return
        if (!bound.isFinite() || !cutoff.isFinite()) return
        charge(4L)
        val previous = scope
        if (previous == null || !compatible(previous, relaxation)) {
            history.clear(report = previous != null)
            scope = relaxation
            scopeCutoff = cutoff
        }
        point = relaxation
        history.record(bound, state.boundSnapshotIdentity)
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
        if (committed != variable || cancelled()) return
        report(if (apply) "COMMIT_CHANGED" else "COMMIT_WITHHELD")
        if (expectedCheckedReference) report(if (apply) "REFERENCE_COMMIT_CHANGED" else "REFERENCE_COMMIT_WITHHELD")
        val split = floor(expectedPoint)
        val adjacent = when (decision) {
            is SearchDecision.IntAtMost -> decision.upper.toDouble() == split
            is SearchDecision.IntAtLeast -> decision.lower.toDouble() == split + 1.0
            is SearchDecision.Bool -> true
            else -> false
        }
        if (adjacent) report(if (apply) "COMMIT_CHANGED_ADJACENT" else "COMMIT_WITHHELD_ADJACENT")
    }

    fun pick(
        engine: LpEngine, session: PropagationSession, baseline: VarRef, value: (VarRef) -> Double,
    ): VarRef {
        val current = point ?: return baseline
        if (!engine.ownsCheckedBranchPoint(current.model)) {
            if (history.hasReliableHistory) report("STALE_POINT")
            return baseline
        }
        expectedCheckedReference = false
        var best = bestReliable(engine, session, baseline, value)
        if (best == baseline && current === optimalPoint) {
            val freshReference = initialize(engine, session, current, baseline, value)
            if (freshReference != null) best = bestReliable(engine, session, baseline, value, freshReference)
        }
        if (best == baseline || engine.params.cancellation()) return baseline
        val result = if (apply) best else baseline
        expected = result
        expectedPoint = value(result)
        report("PROPOSAL_CHANGED")
        return result
    }

    private fun bestReliable(
        engine: LpEngine, session: PropagationSession, baseline: VarRef, value: (VarRef) -> Double,
        freshReference: Double = Double.NaN,
    ): VarRef {
        if (!history.hasReliableHistory) return baseline
        report("RELIABLE_POINT")
        charge(1L)
        val forecast = history.estimate(baseline, value(baseline))
        val useFreshReference = !forecast.isFinite() && freshReference.isFinite()
        val ordinary = if (useFreshReference) freshReference else forecast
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
        if (best != baseline && useFreshReference) {
            expectedCheckedReference = true
            report("REFERENCE_CHANGED")
        }
        return best
    }

    private fun initialize(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation,
        baseline: VarRef, value: (VarRef) -> Double,
    ): Double? {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return null
        if (initializedParent === anchor || engine.params.cancellation()) return null
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
        val scan = 6L * current.colVarId.size
        if (allowance - scan < MIN_WORK) {
            report("PROBE_BUDGET")
            return null
        }
        val ordinary = target(current, baseline, value(baseline), anchor) ?: return null
        initializedParent = anchor
        charge(scan)
        probeWork += scan
        val challenger = challenger(engine, session, current, baseline, value, anchor) ?: return null
        val started = probeWork
        val reference = if (ordinary.missing != null) probe(engine, current, ordinary, anchor, allowance - scan) else null
        val remaining = allowance - scan - (probeWork - started)
        if (challenger.missing != null && remaining >= MIN_WORK) probe(engine, current, challenger, anchor, remaining)
        if (probeWork == started) return null
        val local = history.checkedReferenceScore(reference?.down, reference?.up, anchor)
        if (local.isFinite()) report("REFERENCE_CHECKED")
        return local
    }

    private fun challenger(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation, baseline: VarRef,
        value: (VarRef) -> Double, anchor: Any,
    ): Target? {
        var best: Target? = null
        for (column in current.colVarId.indices) {
            if (column % 128 == 0 && engine.params.cancellation()) return null
            val id = current.colVarId[column]
            if (id < 0) continue
            val variable = if (current.colIsBool[column]) VarRef.Bool(id) else VarRef.IntVar(id)
            if (variable == baseline) continue
            val open = if (variable is VarRef.Bool) session.needsBoolDecision(id) else session.needsIntDecision(id)
            if (!open) continue
            val candidate = target(current, variable, value(variable), anchor) ?: continue
            val previous = best
            if (previous == null || candidate.precedes(previous)) best = candidate
        }
        return best
    }

    private fun Target.precedes(other: Target): Boolean {
        fun directions(target: Target): Int = when (target.missing) {
            null -> 0
            LpProbeDirections.BOTH -> 2
            else -> 1
        }
        val requested = directions(this)
        val previous = directions(other)
        return requested < previous || requested == previous && fractionality > other.fractionality
    }

    private fun target(current: LpRelaxation, variable: VarRef, value: Double, anchor: Any): Target? {
        if (!value.isFinite() || variable is VarRef.Bool && value !in 0.0..1.0) return null
        val fraction = value - floor(value)
        val fractionality = minOf(fraction, 1.0 - fraction)
        if (fractionality <= 1e-6) return null
        val column = when (variable) {
            is VarRef.IntVar -> current.intColOf.getOrElse(variable.varId) { -1 }
            is VarRef.Bool -> current.boolColOf.getOrElse(variable.varId) { -1 }
        }
        if (column < 0) return null
        val down = history.needsProbe(variable, false, anchor)
        val up = history.needsProbe(variable, true, anchor)
        val missing = when {
            down && up -> LpProbeDirections.BOTH
            down -> LpProbeDirections.DOWN
            up -> LpProbeDirections.UP
            history.estimate(variable, value).isFinite() -> null
            else -> return null
        }
        return Target(variable, column, value, fractionality, missing)
    }

    private fun probe(
        engine: LpEngine, current: LpRelaxation, target: Target, anchor: Any, allowance: Long,
    ): LpNumericalDirectionalBounds? {
        val missing = target.missing ?: return null
        report("PROBE_OFFER_" + missing.name)
        val split = floor(target.value).toLong()
        val checked = engine.checkNumericalBranch(current.model, target.column, split, allowance, missing) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
        } ?: return null
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return null
        checked.down?.let { history.recordProbe(target.variable, target.value, false, it, anchor) }
        checked.up?.let { history.recordProbe(target.variable, target.value, true, it, anchor) }
        return checked
    }

    fun finishNode() = history.finishNode()

    fun infeasible() {
        point = null
        optimalPoint = null
        history.infeasible()
    }

    fun clear() {
        if (scope != null) history.clear()
        scope = null
        point = null
        optimalPoint = null
        initializedParent = null
        expected = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private companion object {
        const val WORK_SHARE = 32L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
