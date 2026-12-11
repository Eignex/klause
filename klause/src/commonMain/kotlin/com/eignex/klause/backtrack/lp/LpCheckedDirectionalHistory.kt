package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.LpExactState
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
    private val restartWindow = LpCheckedRestartWindow()
    private val history = LpDirectionalHistory(::report, charge = charge, remainsFresh = restartWindow::fresh)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var pointBound = Double.NaN
    private var seeds: MutableMap<VarRef, ProbeSeed>? = null
    private var carriedSeeds: Map<VarRef, ProbeSeed>? = null
    private var pendingSeeds: RestartSeedTransfer? = null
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
    private var tracedReference: VarRef? = null

    fun beginNode(depth: Int, bound: Double) {
        restartWindow.beginNode()
        tracedReference = null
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
        val previous = scope
        if (previous == null || !compatible(previous, relaxation)) {
            history.clear(report = previous != null)
            val transfer = pendingSeeds
            pendingSeeds = null
            seeds = null
            carriedSeeds = null
            if (transfer != null && compatible(transfer.scope, relaxation)) {
                carriedSeeds = transfer.seeds
                report("RESTART_MATCHED")
            } else {
                restartWindow.clearPoints()
            }
            scope = relaxation
            scopeCutoff = cutoff
        }
        restartWindow.checkedPoint()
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
        val ordinaryValue = value(baseline)
        var bestScore = history.estimate(baseline, ordinaryValue)
        if (!bestScore.isFinite()) {
            report("VARIABLE_REFERENCE_MISSING")
            traceReference(engine, session, current, baseline, ordinaryValue, value)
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

    private fun traceReference(
        engine: LpEngine, session: PropagationSession, current: LpRelaxation,
        baseline: VarRef, ordinaryValue: Double, value: (VarRef) -> Double,
    ) {
        val state = current.model.exactState ?: return
        val prior = carriedSeeds?.get(baseline)
        val local = seeds?.get(baseline)
        val fraction = ordinaryValue - floor(ordinaryValue)
        tracedReference = baseline
        trace(
            "stage=reference variable=${baseline.varId} boolean=${baseline is VarRef.Bool}" +
                " value=$ordinaryValue fraction=$fraction cutoff=$cutoff bound=$pointBound" +
                " optimum=${point === optimalPoint} allowance=${probeAllowance(engine)} retired=$probesRetired" +
                " alreadyInitialized=${initializedParent === state.boundSnapshotIdentity}" +
                " carried=${prior != null} carriedFresh=${prior != null && restartWindow.canCarry(prior.stamp)}" +
                " local=${local != null} localSame=${local?.parent === state.boundSnapshotIdentity} " +
                history.describeReference(baseline, state.boundSnapshotIdentity),
        )
        history.visitDiagnosticScores(value) { candidate, score ->
            if (candidate == baseline) return@visitDiagnosticScores
            val open = when (candidate) {
                is VarRef.Bool -> session.needsBoolDecision(candidate.varId)
                is VarRef.IntVar -> session.needsIntDecision(candidate.varId)
            }
            trace("stage=rival variable=${candidate.varId} boolean=${candidate is VarRef.Bool} open=$open score=$score")
        }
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
        if (tracedReference == variable) {
            trace("stage=order alternatives=${alternatives.size} value=$value retired=$probesRetired")
        }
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
            initialize(engine, current, variable, value)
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
    ) {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return
        val tracing = tracedReference == variable
        if (tracing) trace("stage=initialize alreadyInitialized=${initializedParent === anchor}")
        if (initializedParent === anchor || engine.params.cancellation()) return
        val allowance = probeAllowance(engine) - TARGET_WORK
        if (allowance < MIN_WORK) {
            report("PROBE_BUDGET")
            return
        }
        charge(TARGET_WORK)
        probeWork += TARGET_WORK
        if (variable is VarRef.Bool && value !in 0.0..1.0) return
        val fraction = value - floor(value)
        if (minOf(fraction, 1.0 - fraction) <= 1e-6) return
        val column = when (variable) {
            is VarRef.IntVar -> current.intColOf.getOrElse(variable.varId) { -1 }
            is VarRef.Bool -> current.boolColOf.getOrElse(variable.varId) { -1 }
        }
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
        report("PROBE_OFFER_" + missing.name)
        val split = floor(value).toLong()
        val checked = engine.checkNumericalBranch(
            current.model, column, split, allowance, missing, retainDeductions,
        ) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
            if (tracing) trace("stage=probe-work work=${metrics.work} decline=${metrics.decline}")
        } ?: return
        if (tracing) trace("stage=probe-result directions=$missing down=${checked.down} up=${checked.up}")
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        acceptBilateralSeed(current, variable, value, checked)
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
    }

    private fun acceptBilateralSeed(
        current: LpRelaxation, variable: VarRef, value: Double, checked: LpNumericalDirectionalBounds,
    ) {
        if (!restartWindow.collectsSeeds) return
        val fraction = value - floor(value)
        val lower = checked.down ?: return
        val upper = checked.up ?: return
        val down = (lower - pointBound) / fraction
        val up = (upper - pointBound) / (1.0 - fraction)
        if (!down.isFinite() || !up.isFinite() || down <= 0.0 || up <= 0.0) return
        val state = current.model.exactState ?: return
        val signature = boundsFingerprint(state)
        charge(8L)
        if (point !== current) return
        val prior = carriedSeeds?.get(variable)
        if (prior != null && restartWindow.canCarry(prior.stamp) &&
            signature != prior.bounds && agrees(prior.down, down) && agrees(prior.up, up)
        ) {
            history.introduceCheckedProbeSeed(
                variable, state.boundSnapshotIdentity, prior.parent, prior.stamp, prior.down, prior.up,
            )
        }
        val retained = seeds ?: HashMap<VarRef, ProbeSeed>().also { seeds = it }
        retained[variable] = ProbeSeed(state.boundSnapshotIdentity, restartWindow.node, signature, down, up)
    }

    private fun agrees(first: Double, second: Double): Boolean = maxOf(first, second) <= 2.0 * minOf(first, second)

    private fun boundsFingerprint(state: LpExactState): Int {
        val model = state.model
        charge(12L * model.n)
        var result = 0
        for (index in 0 until model.n) {
            val bounds = model.column(index).bounds
            val lower = bounds.lower
            val upper = bounds.upper
            result = 31 * result + (lower?.number?.value?.hashCode() ?: 0)
            result = 31 * result + (upper?.number?.value?.hashCode() ?: 0)
            result = 31 * result + (if (lower?.strict == true) 1 else 0) + (if (upper?.strict == true) 2 else 0)
        }
        return result
    }

    private fun probeAllowance(engine: LpEngine): Long {
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        return minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
    }

    fun finishNode() = history.finishNode()

    fun infeasible() {
        point = null
        pointBound = Double.NaN
        optimalPoint = null
        history.infeasible()
    }

    fun clear(searchRestart: Boolean = false) {
        val mayTransfer = searchRestart && restartWindow.restart()
        val current = scope
        val retained = seeds
        pendingSeeds = if (mayTransfer && current != null && !retained.isNullOrEmpty()) {
            report("RESTART_SEEDS")
            RestartSeedTransfer(current, retained)
        } else null
        seeds = null
        carriedSeeds = null
        if (pendingSeeds == null) restartWindow.clearPoints()
        if (scope != null) history.clear()
        scope = null
        point = null
        pointBound = Double.NaN
        optimalPoint = null
        initializedParent = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private fun trace(event: String) =
        println("c restart-reference owner=${hashCode()} node=${restartWindow.node} $event")

    private class ProbeSeed(val parent: Any, val stamp: Long, val bounds: Int, val down: Double, val up: Double)

    private class RestartSeedTransfer(val scope: LpRelaxation, val seeds: Map<VarRef, ProbeSeed>)

    private companion object {
        const val APPLY_VARIABLE = true
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
