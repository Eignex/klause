package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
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
    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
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
    private var pendingConfirmation: VarRef? = null
    private var confirmedVariable: VarRef? = null
    private var proposedConfirmation = false
    private var expectedConfirmation = false
    private var paidPairSinceRestart = false
    private var unproductiveRestarts = 0
    private var reliableHistorySeen = false
    private val trainBeforeRanking: Boolean
        get() = !reliableHistorySeen && unproductiveRestarts >= TRAIN_AFTER_RESTARTS

    fun beginNode(depth: Int, bound: Double) {
        cutoff = bound
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        proposedConfirmation = false
        expectedConfirmation = false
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
            pendingConfirmation = null
            confirmedVariable = null
            scope = relaxation
            scopeCutoff = cutoff
        }
        point = relaxation
        history.record(bound, state.boundSnapshotIdentity)
        if (history.hasReliableHistory) reliableHistorySeen = true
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
    }

    fun recordChargedDecision(decision: SearchDecision, cancelled: ExecutionControl) {
        val expected = expectedFirst
        val variableAlternatives = expectedVariableAlternatives
        val confirmed = expectedConfirmation
        if (expected == null && variableAlternatives == null) return
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        expectedConfirmation = false
        if (cancelled()) return
        if (decision === expected) report(if (apply) "SIDE_COMMIT_CHANGED" else "SIDE_COMMIT_WITHHELD")
        if (variableAlternatives?.any { decision === it } == true) {
            report(if (apply && APPLY_VARIABLE) "VARIABLE_COMMIT_CHANGED" else "VARIABLE_COMMIT_WITHHELD")
            if (confirmed) {
                report(if (apply && APPLY_VARIABLE) "CONFIRMED_COMMIT_CHANGED" else "CONFIRMED_COMMIT_WITHHELD")
            }
        }
    }

    fun pick(
        engine: LpEngine, session: PropagationSession, baseline: VarRef, value: (VarRef) -> Double,
    ): VarRef {
        val current = point ?: return baseline
        if (trainBeforeRanking && !probesRetired && current === optimalPoint &&
            engine.ownsCheckedBranchPoint(current.model)
        ) {
            confirmPending(engine, session, current, baseline, value)
        }
        if (point !== current || !history.hasReliableHistory || !engine.ownsCheckedBranchPoint(current.model) ||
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
            if (!open(session, candidate)) return@forEachCandidate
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
        proposedConfirmation = best == confirmedVariable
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
        engine: LpEngine, session: PropagationSession, variable: VarRef, alternatives: List<SearchDecision>,
        value: (VarRef) -> Double,
    ): List<SearchDecision> {
        val ordered = orderChildren(engine, session, variable, value(variable), alternatives, value)
        if (proposedVariable == variable && ordered.isNotEmpty()) {
            expectedVariableAlternatives = ordered
            expectedConfirmation = proposedConfirmation
        }
        proposedVariable = null
        proposedConfirmation = false
        return ordered
    }

    private fun orderChildren(
        engine: LpEngine, session: PropagationSession, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
        valueOf: (VarRef) -> Double,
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
            val seed = if (trainBeforeRanking && pendingConfirmation == null) {
                alternativeSeed(engine, session, current, variable, valueOf)
            } else null
            if (seed == null) initialize(engine, current, variable, value)
            else initialize(engine, current, seed, valueOf(seed), retainDeductions = false, seedAlternative = true)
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

    private fun open(session: PropagationSession, variable: VarRef): Boolean = when (variable) {
        is VarRef.Bool -> session.needsBoolDecision(variable.varId)
        is VarRef.IntVar -> session.needsIntDecision(variable.varId)
    }

    private fun alternativeSeed(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation, ordinary: VarRef,
        value: (VarRef) -> Double,
    ): VarRef? {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return null
        if (initializedParent === anchor || engine.params.cancellation()) return null
        val scan = 8L * current.colVarId.size
        if (probeAllowance(engine) - scan - TARGET_WORK < MIN_WORK) return null
        charge(scan)
        probeWork += scan
        var target: VarRef? = null
        var bestDistance = 1e-6
        for (index in current.colVarId.indices) {
            if (index % 128 == 0 && engine.params.cancellation()) return null
            val id = current.colVarId[index]
            if (id < 0) continue
            val candidate = if (current.colIsBool[index]) VarRef.Bool(id) else VarRef.IntVar(id)
            if (candidate == ordinary || !open(session, candidate)) continue
            val point = value(candidate)
            if (!splittable(session, candidate, point)) continue
            val fraction = point - floor(point)
            val distance = minOf(fraction, 1.0 - fraction)
            if (distance > bestDistance) {
                bestDistance = distance
                target = candidate
            }
        }
        return target.takeIf { point === current && engine.ownsCheckedBranchPoint(current.model) &&
            !engine.params.cancellation() }
    }

    private fun confirmPending(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation, ordinary: VarRef,
        value: (VarRef) -> Double,
    ) {
        val candidate = pendingConfirmation ?: return
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return
        if (candidate == ordinary || initializedParent === anchor || engine.params.cancellation()) return
        charge(8L)
        probeWork += 8L
        if (point !== current) return
        if (!open(session, candidate)) {
            report("CONFIRM_CLOSED")
            return
        }
        if (!history.hasUnconfirmedPair(candidate, anchor)) {
            if (!history.hasUnconfirmedPair(candidate)) pendingConfirmation = null
            report("CONFIRM_HISTORY_UNAVAILABLE")
            return
        }
        if (history.hasUnconfirmedPair(ordinary)) return
        val point = value(candidate)
        if (!splittable(session, candidate, point) || column(current, candidate) < 0) {
            report("CONFIRM_SPLIT_UNAVAILABLE")
            return
        }
        if (probeAllowance(engine) - TARGET_WORK < MIN_WORK || engine.params.cancellation()) return
        initialize(engine, current, candidate, point, retainDeductions = false, confirming = true)
    }

    private fun fractional(variable: VarRef, value: Double): Boolean {
        if (!value.isFinite() || (variable is VarRef.Bool && value !in 0.0..1.0)) return false
        val fraction = value - floor(value)
        return minOf(fraction, 1.0 - fraction) > 1e-6
    }

    private fun splittable(session: PropagationSession, variable: VarRef, value: Double): Boolean {
        if (!fractional(variable, value)) return false
        if (variable !is VarRef.IntVar) return true
        val domain = session.intDomain(variable.varId)
        val split = floor(value).toLong()
        return domain.min <= split && domain.max > split
    }

    private fun column(current: LpRelaxation, variable: VarRef): Int = when (variable) {
        is VarRef.IntVar -> current.intColOf.getOrElse(variable.varId) { -1 }
        is VarRef.Bool -> current.boolColOf.getOrElse(variable.varId) { -1 }
    }

    private fun initialize(
        engine: LpEngine, current: LpRelaxation, variable: VarRef, value: Double, retainDeductions: Boolean = true,
        confirming: Boolean = false, seedAlternative: Boolean = false,
    ) {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return
        if (initializedParent === anchor || engine.params.cancellation()) return
        val allowance = probeAllowance(engine) - TARGET_WORK
        if (allowance < MIN_WORK) {
            report("PROBE_BUDGET")
            return
        }
        charge(TARGET_WORK)
        probeWork += TARGET_WORK
        if (!fractional(variable, value)) return
        val column = column(current, variable)
        if (column < 0) return
        val down = history.needsProbe(variable, false, anchor)
        val up = history.needsProbe(variable, true, anchor)
        val missing = when {
            down && up -> LpProbeDirections.BOTH
            down -> LpProbeDirections.DOWN
            up -> LpProbeDirections.UP
            else -> return
        }
        initializedParent = anchor
        if (confirming) {
            pendingConfirmation = null
            report("CONFIRM_OFFER")
        }
        if (seedAlternative) report("CONFIRM_ALTERNATIVE_OFFER")
        report("PROBE_OFFER_" + missing.name)
        val split = floor(value).toLong()
        val checked = engine.checkNumericalBranch(
            current.model, column, split, allowance, missing, retainDeductions,
        ) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
        } ?: return
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
        if (history.hasReliableHistory) reliableHistorySeen = true
        if (checked.down != null && checked.up != null) {
            if (confirming) {
                report("CONFIRM_BOTH_CHECKED")
                probeWork += 2L
                if (history.score(variable, value).isFinite()) {
                    confirmedVariable = variable
                    report("CONFIRM_RELIABLE")
                }
            } else if (retainDeductions || seedAlternative) {
                paidPairSinceRestart = true
                if (trainBeforeRanking && pendingConfirmation == null) {
                    charge(2L)
                    probeWork += 2L
                    if (history.hasUnconfirmedPair(variable)) {
                        pendingConfirmation = variable
                        report("CONFIRM_SEEDED")
                        if (seedAlternative) report("CONFIRM_ALTERNATIVE_SEEDED")
                    }
                }
            }
        }
    }

    private fun probeAllowance(engine: LpEngine): Long {
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        return minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
    }

    fun finishNode() = history.finishNode()

    fun infeasible() {
        point = null
        optimalPoint = null
        history.infeasible()
    }

    fun clear(searchRestart: Boolean = false) {
        if (searchRestart && !reliableHistorySeen) {
            val alreadyTraining = trainBeforeRanking
            unproductiveRestarts = if (paidPairSinceRestart) minOf(unproductiveRestarts + 1, TRAIN_AFTER_RESTARTS) else 0
            if (!alreadyTraining && trainBeforeRanking) report("CONFIRM_RESTART_ADMISSION")
        } else if (!searchRestart) {
            unproductiveRestarts = 0
            reliableHistorySeen = false
        }
        paidPairSinceRestart = false
        if (scope != null) history.clear()
        scope = null
        point = null
        optimalPoint = null
        initializedParent = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        pendingConfirmation = null
        confirmedVariable = null
        proposedConfirmation = false
        expectedConfirmation = false
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private companion object {
        const val APPLY_VARIABLE = true
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
        const val TRAIN_AFTER_RESTARTS = 2
    }
}
