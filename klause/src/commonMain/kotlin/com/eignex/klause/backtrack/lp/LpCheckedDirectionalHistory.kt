package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpProbeDirections
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.magnitudeBitLength
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp

internal class LpCheckedDirectionalHistory(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
) {
    private class PaidParent(val variable: VarRef, val anchor: Any, val model: ExactLpModel, val bound: Double)
    private class PaidTransition(
        val previous: PaidParent, val latest: PaidParent, val directions: LpProbeDirections, val remainingWork: Long,
    )
    private class Replacement(val parent: PaidParent, val direction: LpProbeDirections, val allowance: Long)

    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var paidParent: PaidParent? = null
    private var paidTransition: PaidTransition? = null
    private var replacement: Replacement? = null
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
        cutoff = bound
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        point = null
        optimalPoint = null
        paidTransition = null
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
            paidParent = null
            paidTransition = null
            replacement = null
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
        valueAt: (VarRef) -> Double,
    ): List<SearchDecision> {
        val ordered = orderChildren(engine, variable, value, alternatives, valueAt)
        if (proposedVariable == variable && ordered.isNotEmpty()) expectedVariableAlternatives = ordered
        proposedVariable = null
        return ordered
    }

    private fun orderChildren(
        engine: LpEngine, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
        valueAt: (VarRef) -> Double,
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
            initialize(engine, current, variable, value, valueAt = valueAt)
        }
        if (!history.hasValueHistory || !engine.ownsCheckedBranchPoint(current.model) ||
            engine.params.cancellation()
        ) return alternatives
        val preferUp = history.preferGainDirection(variable, value) ?: return alternatives
        val duplicate = preferUp != firstIsUp && discardRepeatedPaidEvidence(engine, current, variable)
        if (!duplicate) report("SIDE_RELIABLE")
        if (preferUp == firstIsUp || engine.params.cancellation()) return alternatives
        if (!probesRetired) {
            probesRetired = true
            paidParent = null
            paidTransition = null
            replacement = null
            report("PROBES_RETIRED")
        }
        if (duplicate) return alternatives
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
        valueAt: ((VarRef) -> Double)? = null,
    ) {
        val state = current.model.exactState ?: return
        val anchor = state.boundSnapshotIdentity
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
        val beforeComparison = probeWork
        val priorPaid = paidParent
        if (retainDeductions && missing != LpProbeDirections.BOTH && priorPaid?.variable == variable &&
            adjacentBound(priorPaid.bound, history.parentBound) &&
            history.hasRecentDirection(variable, missing == LpProbeDirections.UP, priorPaid.anchor)
        ) {
            val comparisonAllowance = minOf(allowance, probeAllowance(engine))
            val cancellation = engine.params.cancellation or ExecutionControl { engine.lpWorkAllowanceSpent() }
            if (sameEffectiveParent(priorPaid.model, state.model, comparisonAllowance, cancellation) == true &&
                !cancellation()
            ) {
                replacement = Replacement(priorPaid, missing, allowance - (probeWork - beforeComparison))
                report("PROBE_REPEATED_EFFECTIVE_PARENT_" + missing.name)
                return
            }
        }
        val request = replacement
        if (valueAt != null && missing == LpProbeDirections.BOTH && request != null &&
            request.parent.variable != variable
        ) {
            replacement = null
            if (replaceDirection(engine, current, request, allowance, valueAt)) return
        }
        val remaining = allowance - (probeWork - beforeComparison)
        if (remaining < MIN_WORK || engine.params.cancellation()) return
        val split = floor(value).toLong()
        report("PROBE_OFFER_" + missing.name)
        val beforeCheck = probeWork
        val checked = engine.checkNumericalBranch(
            current.model, column, split, remaining, missing, retainDeductions,
        ) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
        } ?: return
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
        if (!retainDeductions) return
        val completed = when (missing) {
            LpProbeDirections.BOTH -> checked.down != null && checked.up != null &&
                history.hasRecentPair(variable, anchor)
            LpProbeDirections.DOWN -> checked.down != null
            LpProbeDirections.UP -> checked.up != null
        }
        if (!completed) return
        val previous = paidParent
        if (missing != LpProbeDirections.BOTH && previous?.variable != variable) return
        val latest = PaidParent(variable, anchor, state.model, history.parentBound)
        if (previous != null && previous.variable == variable) {
            paidTransition = PaidTransition(previous, latest, missing, remaining - (probeWork - beforeCheck))
        }
        if (missing == LpProbeDirections.BOTH) paidParent = latest
    }

    private fun replaceDirection(
        engine: LpEngine, current: LpRelaxation, request: Replacement, allowance: Long, valueAt: (VarRef) -> Double,
    ): Boolean {
        val state = current.model.exactState ?: return false
        val anchor = state.boundSnapshotIdentity
        val target = request.parent.variable
        val up = request.direction == LpProbeDirections.UP
        if (!history.hasRecentDirection(target, up, request.parent.anchor) ||
            !history.needsProbe(target, up, anchor) || history.needsProbe(target, !up, anchor)
        ) return false
        val funded = minOf(allowance, request.allowance, probeAllowance(engine))
        if (funded < MIN_WORK + TARGET_WORK) return false
        charge(TARGET_WORK)
        probeWork += TARGET_WORK
        val value = valueAt(target)
        val split = floor(value)
        val fraction = value - split
        if (!value.isFinite() || minOf(fraction, 1.0 - fraction) <= 1e-6 ||
            (target is VarRef.Bool && value !in 0.0..1.0)
        ) {
            report("REPLACEMENT_NO_FRACTIONAL_POINT")
            return false
        }
        val column = when (target) {
            is VarRef.Bool -> current.boolColOf.getOrElse(target.varId) { -1 }
            is VarRef.IntVar -> current.intColOf.getOrElse(target.varId) { -1 }
        }
        if (column < 0) return false
        val stop = engine.params.cancellation or ExecutionControl { engine.lpWorkAllowanceSpent() }
        val beforeComparison = probeWork
        val distinct = sameEffectiveParent(request.parent.model, state.model, funded - TARGET_WORK - MIN_WORK, stop)
        val budget = funded - TARGET_WORK - (probeWork - beforeComparison)
        if (distinct != false || budget < MIN_WORK || stop()) {
            report("REPLACEMENT_NO_DISTINCT_PARENT")
            return false
        }
        report("REPLACEMENT_OFFER_" + request.direction.name)
        val bounds = engine.checkNumericalBranch(
            current.model, column, split.toLong(), budget, request.direction, retainDeductions = false,
        ) { metrics -> probeWork += metrics.work }
        val bound = if (up) bounds?.up else bounds?.down
        if (bound != null && engine.ownsCheckedBranchPoint(current.model) && !engine.params.cancellation()) {
            history.recordProbe(target, value, up, bound, anchor)
            report("REPLACEMENT_CHECKED_" + request.direction.name)
        }
        return true
    }

    private fun discardRepeatedPaidEvidence(
        engine: LpEngine, current: LpRelaxation, variable: VarRef,
    ): Boolean {
        val pair = paidTransition ?: return false
        if (pair.latest.variable != variable ||
            pair.latest.anchor !== current.model.exactState?.boundSnapshotIdentity ||
            !history.usesPair(variable, pair.previous.anchor, pair.latest.anchor, pair.directions)
        ) return false
        if (!adjacentBound(pair.previous.bound, pair.latest.bound)) return false
        val allowance = minOf(pair.remainingWork, probeAllowance(engine))
        val cancellation = engine.params.cancellation or ExecutionControl { engine.lpWorkAllowanceSpent() }
        if (sameEffectiveParent(pair.previous.model, pair.latest.model, allowance, cancellation) != true) return false
        if (cancellation() ||
            !history.discardDuplicatePair(variable, pair.previous.anchor, pair.latest.anchor, pair.directions)
        ) {
            return false
        }
        paidParent = pair.previous
        paidTransition = null
        report("SIDE_DUPLICATE_EFFECTIVE_PARENT")
        if (pair.directions != LpProbeDirections.BOTH) report("SIDE_DUPLICATE_EFFECTIVE_PARENT_" + pair.directions.name)
        return true
    }

    private fun adjacentBound(previous: Double, latest: Double): Boolean =
        previous >= latest.nextDown() && previous <= latest.nextUp()

    private fun sameEffectiveParent(
        previous: ExactLpModel, model: ExactLpModel, allowance: Long, cancellation: ExecutionControl,
    ): Boolean? {
        if (previous === model) return true
        if (previous.numVars != model.numVars || BOUND_CHECK_WORK * model.numVars > allowance) return null
        var work = 0L
        var complete = true
        val equal = (0 until model.numVars).all { index ->
            if (index % 128 == 0 && cancellation()) {
                complete = false
                return@all false
            }
            val before = previous.column(index)
            val after = model.column(index)
            work += BOUND_CHECK_WORK
            if (before === after) return@all true
            val comparing = compareWork(before.origin, after.origin) +
                compareWork(before.bounds.lower?.number, after.bounds.lower?.number) +
                compareWork(before.bounds.upper?.number, after.bounds.upper?.number)
            val reserved = BOUND_CHECK_WORK * (model.numVars - 1 - index)
            if (comparing + reserved > allowance - work) {
                complete = false
                return@all false
            }
            work += comparing
            before.origin == after.origin &&
                sameSide(before.bounds.lower, after.bounds.lower) && sameSide(before.bounds.upper, after.bounds.upper)
        }
        charge(work)
        probeWork += work
        return equal.takeIf { complete }
    }

    private fun sameSide(before: ExactLpSide?, after: ExactLpSide?): Boolean =
        before?.number == after?.number && before?.strict == after?.strict

    private fun compareWork(before: ExactLpNumber?, after: ExactLpNumber?): Long {
        if (before === after || before == null || after == null) return 0L
        val a = before.value
        val b = after.value
        val numeratorBits = maxOf(a.num.magnitudeBitLength(), b.num.magnitudeBitLength())
        val denominatorBits = maxOf(a.den.magnitudeBitLength(), b.den.magnitudeBitLength())
        return (numeratorBits.toLong() + Int.SIZE_BITS - 1) / Int.SIZE_BITS +
            (denominatorBits.toLong() + Int.SIZE_BITS - 1) / Int.SIZE_BITS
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

    fun clear() {
        if (scope != null) history.clear()
        scope = null
        point = null
        optimalPoint = null
        initializedParent = null
        paidParent = null
        paidTransition = null
        replacement = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
    }

    private fun report(stage: String) = observe("NUMERICAL_CHECKED_HISTORY_" + stage)

    private companion object {
        const val APPLY_VARIABLE = true
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val BOUND_CHECK_WORK = 4L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
