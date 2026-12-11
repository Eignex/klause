package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.LpModel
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
    private class WorkstopParent(val model: ExactLpModel, val node: Long, val split: Double, val costSign: Int)

    private val history = LpDirectionalHistory(::report, charge = charge)
    private val lastWorkstopParents = HashMap<VarRef, WorkstopParent>()
    private var nodeClock = 0L
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var pointCertificate: FloatDeductionCertificate? = null
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var probeWork = 0L
    private var probesRetired = false
    private var variableProbeAttempted = false
    private var variableCensusParent: Any? = null
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var uncappedEpoch = 0
    private var expectedFirst: SearchDecision? = null
    private var proposedVariable: VarRef? = null
    private var expectedVariableAlternatives: List<SearchDecision>? = null

    fun beginNode(depth: Int, bound: Double) {
        nodeClock++
        cutoff = bound
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        point = null
        pointCertificate = null
        optimalPoint = null
        history.beginNode(depth)
    }

    fun recordOptimum(relaxation: LpRelaxation) {
        optimalPoint = relaxation
    }

    fun record(relaxation: LpRelaxation, bound: Double, certificate: FloatDeductionCertificate? = null) {
        val state = relaxation.model.exactState ?: return
        if (!bound.isFinite() || cutoff.isNaN() || cutoff == Double.NEGATIVE_INFINITY) return
        charge(4L)
        val previous = scope
        if (previous == null || !compatible(previous, relaxation)) {
            if (cutoff == Double.POSITIVE_INFINITY) uncappedEpoch++
            lastWorkstopParents.clear()
            if (previous != null) traceUncapped("SCOPE_CHANGED")
            history.clear(report = previous != null)
            scope = relaxation
            scopeCutoff = cutoff
        }
        traceUncapped(if (relaxation === optimalPoint) "CHECKED_OPTIMUM" else "CHECKED_WITHOUT_OPTIMUM")
        point = relaxation
        pointCertificate = certificate.takeIf { cutoff == Double.POSITIVE_INFINITY }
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
        if (point != null) traceUncapped(if (value.isFinite()) "BRANCH_VALUE" else "BRANCH_NO_VALUE")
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
        val decline = when {
            alternatives.size != 2 -> "ORDER_ALTERNATIVE_COUNT"
            !value.isFinite() -> "ORDER_NO_VALUE"
            engine.params.cancellation() -> "ORDER_CANCELLED"
            !engine.ownsCheckedBranchPoint(current.model) -> "ORDER_FOREIGN_POINT"
            else -> null
        }
        if (decline != null) {
            traceUncapped(decline)
            return alternatives
        }
        charge(4L)
        val first = alternatives[0]
        val second = alternatives[1]
        val split = floor(value)
        val firstIsUp = side(variable, first, split) ?: return alternatives.also { traceUncapped("ORDER_NONADJACENT") }
        val secondIsUp = side(variable, second, split) ?: return alternatives.also { traceUncapped("ORDER_NONADJACENT") }
        if (firstIsUp == secondIsUp) return alternatives.also { traceUncapped("ORDER_NONADJACENT") }
        traceUncapped(if (current === optimalPoint) "ORDER_ADJACENT_OPTIMUM" else "ORDER_ADJACENT_WITHOUT_OPTIMUM")
        if (cutoff == Double.POSITIVE_INFINITY && current !== optimalPoint) {
            val column = when (variable) {
                is VarRef.IntVar -> current.intColOf.getOrElse(variable.varId) { -1 }
                is VarRef.Bool -> current.boolColOf.getOrElse(variable.varId) { -1 }
            }
            val readiness = if (column < 0) "NO_COLUMN"
            else engine.propagator.branchComponentDiagnostic(current.model, column)
            traceUncapped(readiness)
            if (readiness == "WHOLE_WORK") {
                traceUncapped("WORKSTOP_PROBE_GRANT_${probeAllowance(engine)}")
                traceUncapped("WORKSTOP_NODE_CHARGED_${engine.pendingNodeSolveWork()}")
                val kind = if (variable is VarRef.Bool) "BOOL" else "INT"
                traceUncapped("WORKSTOP_VARIABLE_${uncappedEpoch}_${kind}_${variable.varId}")
                traceWorkstopParent(variable, current.model, column, split)
            }
        }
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
        } ?: return
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
    }

    private fun probeAllowance(engine: LpEngine): Long {
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        return minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
    }

    fun finishNode() = history.finishNode()

    fun infeasible() {
        point = null
        pointCertificate = null
        optimalPoint = null
        history.infeasible()
    }

    fun clear() {
        lastWorkstopParents.clear()
        if (scope != null) {
            traceUncapped("SCOPE_CLEARED")
            history.clear()
        }
        scope = null
        point = null
        pointCertificate = null
        optimalPoint = null
        initializedParent = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private fun traceUncapped(stage: String) {
        if (cutoff == Double.POSITIVE_INFINITY) report("UNCAPPED_$stage")
    }

    private fun traceWorkstopParent(variable: VarRef, pointModel: LpModel, column: Int, split: Double) {
        val model = pointModel.exactState?.model ?: return
        val sign = pointCertificate?.reducedCostSign(column) ?: 0
        val previous = lastWorkstopParents.put(variable, WorkstopParent(model, nodeClock, split, sign))
        val entries = (pointModel.doubleView?.colPtr ?: pointModel.csc.colPtr)[pointModel.n].toLong()
        val rows = pointModel.m.toLong()
        val width = pointModel.numVars.toLong()
        // Even a lean child check reserves this scan before resolving open sides or retaining citations.
        val child = 4L * entries + 10L * width + 8L * rows
        val pricing = 16L * width + 8L * rows
        charge(4L)
        traceUncapped("WORKSTOP_FLOOR_CHILD_${child}_PAIR_${2L * child}_PRICING_MIN_${pricing}")
        traceUncapped("WORKSTOP_REUSED_COST_SIGN_$sign")
        if (previous == null) return
        val equal = previous.model === model || (previous.model.n == model.n && (0 until model.n).all {
            val old = previous.model.column(it).bounds
            val current = model.column(it).bounds
            sameSide(old.lower, current.lower) && sameSide(old.upper, current.upper)
        })
        val location = if (equal) "EQUAL" else "DISTINCT"
        traceUncapped("WORKSTOP_PARENT_${location}_VAR_${variable.varId}_GAP_${nodeClock - previous.node}")
        val splitMatch = if (split == previous.split) "SAME" else "DIFFERENT"
        traceUncapped("WORKSTOP_REPEAT_VAR_${variable.varId}_SPLIT_${splitMatch}_SIGNS_${previous.costSign}_$sign")
    }

    private fun sameSide(left: ExactLpSide?, right: ExactLpSide?): Boolean =
        left?.number?.value == right?.number?.value && left?.strict == right?.strict

    private companion object {
        const val APPLY_VARIABLE = true
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
