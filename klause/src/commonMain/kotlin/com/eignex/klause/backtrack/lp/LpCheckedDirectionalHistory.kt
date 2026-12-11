package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.LpNumericalDirectionalBounds
import com.eignex.klause.lp.engine.LpProbeDirections
import com.eignex.klause.lp.engine.LpProbeMetrics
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
    private class OrdinaryChildTrial(
        val parent: LpRelaxation,
        val decision: SearchDecision,
        val depth: Int,
        val parentBound: Double,
        val paidBound: Double?,
        val credit: String,
    ) {
        var entered = false
    }

    private val history = LpDirectionalHistory(::report, charge = charge)
    private var ordinaryChildTrial: OrdinaryChildTrial? = null
    private var depth = 0
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var pointBound = Double.NaN
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var probeWork = 0L
    private var probesRetired = false
    private var variableProbeAttempted = false
    private var variableCensusParent: Any? = null
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var expectedFirst: SearchDecision? = null
    private var proposedVariable: VarRef? = null
    private var expectedVariableAlternatives: List<SearchDecision>? = null

    fun beginNode(depth: Int, bound: Double) {
        ordinaryChildTrial?.let {
            if (!it.entered || it.depth != depth) finishTrial("NOT_ENTERED")
        }
        this.depth = depth
        cutoff = bound
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        point = null
        pointBound = Double.NaN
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
        ordinaryChildTrial?.let { trial ->
            if (trial.entered && trial.depth == depth) {
                finishTrial(if (compatible(trial.parent, relaxation)) compareBounds(trial, bound) else "SCOPE")
            }
        }
        val previous = scope
        if (previous == null || !compatible(previous, relaxation)) {
            history.clear(report = previous != null)
            scope = relaxation
            scopeCutoff = cutoff
        }
        point = relaxation
        pointBound = bound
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

    fun commit(decision: SearchDecision, depth: Int) {
        if (scope != null) history.commit(decision, depth)
        ordinaryChildTrial?.let {
            if (!it.entered) {
                if (depth == it.depth && decision === it.decision) it.entered = true
                else finishTrial("NOT_ENTERED")
            }
        }
    }

    fun recordChargedDecision(decision: SearchDecision, cancelled: ExecutionControl) {
        val expected = expectedFirst
        val variableAlternatives = expectedVariableAlternatives
        if (expected == null && variableAlternatives == null) return
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        if (cancelled()) return
        if (decision === expected) report(if (apply) "SIDE_COMMIT_CHANGED" else "SIDE_COMMIT_WITHHELD")
        if (variableAlternatives?.any { decision === it } == true) {
            report(if (apply && APPLY_VARIABLE) "VARIABLE_COMMIT_CHANGED" else "VARIABLE_COMMIT_WITHHELD")
        }
    }

    fun pick(
        engine: LpEngine, session: PropagationSession, baseline: VarRef, value: (VarRef) -> Double,
    ): VarRef {
        val current = point ?: return baseline
        if (!history.hasReliableHistory || !engine.ownsCheckedBranchPoint(current.model) ||
            engine.params.cancellation()
        ) return baseline
        charge(2L)
        var bestScore = history.estimate(baseline, value(baseline))
        if (!bestScore.isFinite()) {
            report("VARIABLE_REFERENCE_MISSING")
            return baseline
        }
        report("VARIABLE_READY")
        var best = baseline
        var available = false
        history.forEachCandidate({ !engine.params.cancellation() }) { candidate ->
            if (candidate == baseline) return@forEachCandidate
            val open = when (candidate) {
                is VarRef.Bool -> session.needsBoolDecision(candidate.varId)
                is VarRef.IntVar -> session.needsIntDecision(candidate.varId)
            }
            if (!open) return@forEachCandidate
            val score = history.score(candidate, value(candidate))
            if (!score.isFinite()) return@forEachCandidate
            available = true
            if (score > bestScore) {
                bestScore = score
                best = candidate
            }
        }
        if (available) report("VARIABLE_CANDIDATE")
        if (!available && !variableProbeAttempted) {
            val challenger = initializeChallenger(engine, session, current, baseline, bestScore, value)
            if (challenger != null && history.score(challenger, value(challenger)) > bestScore) best = challenger
        }
        if (best == baseline || engine.params.cancellation() || !engine.ownsCheckedBranchPoint(current.model)) {
            return baseline
        }
        val selected = if (apply && APPLY_VARIABLE) best else baseline
        proposedVariable = selected
        report("VARIABLE_PROPOSAL")
        return selected
    }

    private fun initializeChallenger(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation,
        baseline: VarRef, referenceScore: Double, value: (VarRef) -> Double,
    ): VarRef? {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return null
        if (anchor === variableCensusParent || engine.params.cancellation()) return null
        variableCensusParent = anchor
        if (current !== optimalPoint || initializedParent === anchor) {
            report("VARIABLE_INIT_POINT")
            return null
        }
        val scan = 8L * current.colVarId.size
        if (probeAllowance(engine) - scan < MIN_WORK + TARGET_WORK) {
            report("VARIABLE_INIT_BUDGET")
            return null
        }
        charge(scan)
        probeWork += scan
        var fractional = false
        var observed = false
        var chosen: VarRef? = null
        var bestProspect = referenceScore
        for (column in current.colVarId.indices) {
            if (column % 128 == 0 && engine.params.cancellation()) return null
            val id = current.colVarId[column]
            if (id < 0) continue
            val bool = current.colIsBool[column]
            val candidate = if (bool) VarRef.Bool(id) else VarRef.IntVar(id)
            if (candidate == baseline) continue
            val open = if (bool) session.needsBoolDecision(id) else session.needsIntDecision(id)
            if (!open) continue
            val point = value(candidate)
            val offset = point - floor(point)
            val fraction = minOf(offset, 1.0 - offset)
            if (!fraction.isFinite() || fraction <= 1e-6 || (bool && point !in 0.0..1.0)) continue
            fractional = true
            val prospect = history.prospectiveScore(candidate, point)
            if (!prospect.isFinite()) continue
            observed = true
            if (prospect <= bestProspect) continue
            if (!history.needsProbe(candidate, false, anchor) && !history.needsProbe(candidate, true, anchor)) continue
            chosen = candidate
            bestProspect = prospect
        }
        if (chosen == null) {
            report(when {
                observed -> "VARIABLE_INIT_NO_STRONGER_PROSPECT"
                fractional -> "VARIABLE_INIT_NO_HISTORY"
                else -> "VARIABLE_INIT_NO_RIVAL"
            })
            return null
        }
        variableProbeAttempted = true
        report("VARIABLE_INIT_OFFER")
        initialize(engine, current, chosen, value(chosen), retainDeductions = false)
        return chosen
    }

    fun order(
        engine: LpEngine, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
    ): List<SearchDecision> {
        val ordered = orderChildren(engine, variable, value, alternatives)
        if (proposedVariable == variable && ordered.isNotEmpty()) expectedVariableAlternatives = ordered
        proposedVariable = null
        return ordered
    }

    private fun orderChildren(
        engine: LpEngine, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
    ): List<SearchDecision> {
        val current = point ?: return alternatives
        if (alternatives.size != 2 || !value.isFinite() || engine.params.cancellation() ||
            !engine.ownsCheckedBranchPoint(current.model)
        ) return alternatives
        charge(4L)
        val first = alternatives[0]
        val second = alternatives[1]
        val split = floor(value)
        val firstIsUp = side(variable, first, split) ?: return alternatives
        val secondIsUp = side(variable, second, split) ?: return alternatives
        if (firstIsUp == secondIsUp) return alternatives
        if (!probesRetired && current === optimalPoint && !history.estimate(variable, value).isFinite()) {
            val firstCanTrain = !history.hasSample(variable, firstIsUp)
            val firstCheckIndex = if (firstIsUp) 1 else 0
            var successfulChecks = 0
            var savedCertificateWork = 0L
            var firstSharedWork = 0L
            var complementaryWork = 0L
            var complementarySharedWork = 0L
            val checked = initialize(engine, current, variable, value,
                ordinaryFirstUp = firstIsUp.takeIf { firstCanTrain },
            ) { metrics ->
                if (metrics.completed == 1) {
                    if (successfulChecks == firstCheckIndex) {
                        savedCertificateWork = metrics.certificateWork
                        firstSharedWork = metrics.sharedCertificateWork
                    } else {
                        complementaryWork = metrics.certificateWork
                        complementarySharedWork = metrics.sharedCertificateWork
                    }
                    successfulChecks++
                }
            }
            if (firstCanTrain && checked != null && (checked.deferredFirst || checked.down != null && checked.up != null)) {
                val paidBound = if (firstIsUp) checked.up else checked.down
                val beforeTrace = engine.numericalImmediateChildCredit(savedCertificateWork)
                if (beforeTrace == "REOPENED") {
                    val needsParentRows = complementaryWork - complementarySharedWork >
                        engine.numericalImmediateChildMinimumQuote()
                    val shared = if (needsParentRows) firstSharedWork else 0L
                    val avoidable = savedCertificateWork - shared
                    val funding = engine.numericalImmediateChildCredit(avoidable)
                    val firstSide = if (firstIsUp) "UP" else "DOWN"
                    report("ORDINARY_CHILD_MARGINAL_${firstSide}_${funding}_SHARED_${shared}_AVOIDABLE_$avoidable")
                }
                charge(4L)
                val credit = if (checked.deferredFirst) "DEFERRED" else engine.numericalImmediateChildCredit(savedCertificateWork)
                if (credit == "REOPENED") {
                    val quote = engine.numericalImmediateChildSelectorReceipt()
                    report("ORDINARY_CHILD_RECONCILE_${quote}_BEFORE_${beforeTrace}_COMPLEMENT_$complementaryWork")
                }
                ordinaryChildTrial = OrdinaryChildTrial(current, first, depth + 1, pointBound, paidBound, credit)
                report("ORDINARY_CHILD_OFFER")
                report("ORDINARY_CHILD_CREDIT_OFFER_${credit}_SAVE_$savedCertificateWork")
            }
        }
        if (!history.hasValueHistory || !engine.ownsCheckedBranchPoint(current.model) ||
            engine.params.cancellation()
        ) return alternatives
        val preferUp = history.preferGainDirection(variable, value) ?: return alternatives
        report("SIDE_RELIABLE")
        if (preferUp == firstIsUp || engine.params.cancellation()) return alternatives
        if (!probesRetired) {
            probesRetired = true
            report("PROBES_RETIRED")
        }
        report("SIDE_PROPOSAL")
        expectedFirst = if (apply) second else first
        return if (apply) listOf(second, first) else alternatives
    }

    private fun side(variable: VarRef, decision: SearchDecision, split: Double): Boolean? =
        when (decision) {
            is SearchDecision.IntAtMost -> false.takeIf {
                variable == VarRef.IntVar(decision.variable) && decision.upper.toDouble() == split
            }
            is SearchDecision.IntAtLeast -> true.takeIf {
                variable == VarRef.IntVar(decision.variable) && decision.lower.toDouble() == split + 1.0
            }
            is SearchDecision.Bool -> (decision.literal and 1 == 0).takeIf {
                variable == VarRef.Bool(decision.literal ushr 1)
            }
            else -> null
        }

    private fun initialize(
        engine: LpEngine, current: LpRelaxation, variable: VarRef, value: Double, retainDeductions: Boolean = true,
        ordinaryFirstUp: Boolean? = null,
        onCheck: ((LpProbeMetrics) -> Unit)? = null,
    ): LpNumericalDirectionalBounds? {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return null
        if (initializedParent === anchor || engine.params.cancellation()) return null
        val allowance = probeAllowance(engine) - TARGET_WORK
        if (allowance < MIN_WORK) {
            report("PROBE_BUDGET")
            return null
        }
        charge(TARGET_WORK)
        probeWork += TARGET_WORK
        if (variable is VarRef.Bool && value !in 0.0..1.0) return null
        val fraction = value - floor(value)
        if (minOf(fraction, 1.0 - fraction) <= 1e-6) return null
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
            else -> return null
        }
        initializedParent = anchor
        report("PROBE_OFFER_" + missing.name)
        val split = floor(value).toLong()
        val checked = engine.checkNumericalBranch(
            current.model, column, split, allowance, missing, retainDeductions, ordinaryFirstUp,
        ) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
            onCheck?.invoke(metrics)
        } ?: return null
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return null
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
        return checked
    }

    private fun probeAllowance(engine: LpEngine): Long {
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        return minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
    }

    fun finishNode(queryDeniedForDebt: Boolean) {
        if (ordinaryChildTrial?.entered == true) {
            finishTrial("MISSING", if (queryDeniedForDebt) "DEBT" else "OTHER")
        }
        history.finishNode()
    }

    fun infeasible() {
        point = null
        optimalPoint = null
        if (ordinaryChildTrial?.entered == true) finishTrial("INFEASIBLE")
        history.infeasible()
    }

    fun clear() {
        finishTrial("RESET")
        if (scope != null) history.clear()
        scope = null
        point = null
        optimalPoint = null
        initializedParent = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private fun finishTrial(outcome: String, reason: String? = null) {
        val trial = ordinaryChildTrial ?: return
        ordinaryChildTrial = null
        report("ORDINARY_CHILD_$outcome")
        report("ORDINARY_CHILD_CREDIT_${trial.credit}_$outcome" + if (reason != null) "_$reason" else "")
    }

    private fun compareBounds(trial: OrdinaryChildTrial, bound: Double): String {
        val ordinaryGain = bound - trial.parentBound
        val paidBound = trial.paidBound ?: return when {
            !ordinaryGain.isFinite() || ordinaryGain < 0.0 -> "UNUSABLE"
            ordinaryGain == 0.0 -> "ENTERED_ZERO"
            else -> "ENTERED_POSITIVE"
        }
        val paidGain = paidBound - trial.parentBound
        if (!paidGain.isFinite() || !ordinaryGain.isFinite() || minOf(paidGain, ordinaryGain) < 0.0) return "UNUSABLE"
        if (paidGain == 0.0 && ordinaryGain == 0.0) return "AGREE_ZERO"
        return if (maxOf(paidGain, ordinaryGain) <= 2.0 * minOf(paidGain, ordinaryGain)) "AGREE_POSITIVE"
        else "DISAGREE"
    }

    private companion object {
        const val APPLY_VARIABLE = true
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
