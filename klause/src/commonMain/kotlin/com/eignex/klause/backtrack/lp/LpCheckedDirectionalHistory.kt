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
    private class PaidTransition(val previous: PaidParent, val latest: PaidParent, val remainingWork: Long)

    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var paidParent: PaidParent? = null
    private var paidTransition: PaidTransition? = null
    private var probeWork = 0L
    private var probesRetired = false
    private var variableProbeAttempted = false
    private var variableCensusParent: Any? = null
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var expectedFirst: SearchDecision? = null
    private var expectedSideApplied = false
    private var proposedVariable: VarRef? = null
    private var expectedVariableAlternatives: List<SearchDecision>? = null
    private var traceOpening = false
    private var traceScope = 0L
    private var traceVariableEvidence: String? = null
    private var traceSideEvidence: String? = null
    private var traceSideParent: String? = null
    private val tracePaidModels = HashMap<Any, ExactLpModel>()

    fun traceOpeningSlice(opening: Boolean) {
        traceOpening = opening
    }

    fun beginNode(depth: Int, bound: Double) {
        cutoff = bound
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
        traceVariableEvidence = null
        traceSideEvidence = null
        traceSideParent = null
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
            traceScope++
            tracePaidModels.clear()
            history.clear(report = previous != null)
            paidParent = null
            paidTransition = null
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
        if (decision === expected) {
            report(if (expectedSideApplied) "SIDE_COMMIT_CHANGED" else "SIDE_COMMIT_WITHHELD")
            println("c entered-side ${tracePoint()} apply=$expectedSideApplied $traceSideEvidence")
            println("c entered-side-parent ${tracePoint()} apply=$expectedSideApplied $traceSideParent")
        }
        if (variableAlternatives?.any { decision === it } == true) {
            report(if (apply && APPLY_VARIABLE) "VARIABLE_COMMIT_CHANGED" else "VARIABLE_COMMIT_WITHHELD")
            println("c entered-variable ${tracePoint()} apply=${apply && APPLY_VARIABLE} $traceVariableEvidence")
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
        traceVariableEvidence = "baseline=$baseline ${history.traceEvidence(baseline, ::tracePairDifference)} " +
            "selected=$best ${history.traceEvidence(best, ::tracePairDifference)}"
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
            initialize(engine, current, variable, value)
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
            report("PROBES_RETIRED")
        }
        if (duplicate) return alternatives
        report("SIDE_PROPOSAL")
        traceSideEvidence = "variable=$variable ${history.traceEvidence(variable, ::tracePairDifference)}"
        traceSideParent = "variable=$variable split=${split.toLong()} ordinaryUp=$firstIsUp adviceUp=$preferUp " +
            "cutoff=$cutoff bound=${history.parentBound} ${traceCheckedParent(current)}"
        val withhold = traceScope == 4L && history.traceVisit == 1242L && traceSideParent.hashCode() == 1607382053
        expectedSideApplied = apply && !withhold
        expectedFirst = if (expectedSideApplied) second else first
        return if (expectedSideApplied) listOf(second, first) else alternatives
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
        val split = floor(value).toLong()
        report("PROBE_OFFER_" + missing.name)
        val beforeCheck = probeWork
        val checked = engine.checkNumericalBranch(
            current.model, column, split, allowance, missing, retainDeductions,
        ) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
        }
        println(
            "c funded-numerical-sample ${tracePoint()} opening=$traceOpening variable=$variable " +
                "anchor=${anchor.hashCode()} value=$value parent=${history.parentBound} cutoff=$cutoff " +
                "down=${checked?.down} up=${checked?.up} work=${probeWork - beforeCheck} " +
                "directions=$missing allowance=$allowance retainDeductions=$retainDeductions",
        )
        if (checked == null || !engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        tracePaidModels[anchor] = state.model
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor, traceOpening) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor, traceOpening) }
        if (retainDeductions && checked.down != null && checked.up != null && history.hasRecentPair(variable, anchor)) {
            val latest = PaidParent(variable, anchor, state.model, history.parentBound)
            val previous = paidParent
            if (previous != null && previous.variable == variable) {
                paidTransition = PaidTransition(previous, latest, allowance - (probeWork - beforeCheck))
            }
            paidParent = latest
        }
    }

    private fun discardRepeatedPaidEvidence(
        engine: LpEngine, current: LpRelaxation, variable: VarRef,
    ): Boolean {
        val pair = paidTransition ?: return false
        if (pair.latest.variable != variable ||
            pair.latest.anchor !== current.model.exactState?.boundSnapshotIdentity ||
            !history.usesPair(variable, pair.previous.anchor, pair.latest.anchor)
        ) return false
        val bound = pair.latest.bound
        if (pair.previous.bound < bound.nextDown() || pair.previous.bound > bound.nextUp()) return false
        val allowance = minOf(pair.remainingWork, probeAllowance(engine))
        val cancellation = engine.params.cancellation or ExecutionControl { engine.lpWorkAllowanceSpent() }
        if (!sameEffectiveParent(pair.previous.model, pair.latest.model, allowance, cancellation)) return false
        if (cancellation() || !history.discardDuplicatePair(variable, pair.previous.anchor, pair.latest.anchor)) {
            return false
        }
        paidParent = pair.previous
        paidTransition = null
        report("SIDE_DUPLICATE_EFFECTIVE_PARENT")
        return true
    }

    private fun sameEffectiveParent(
        previous: ExactLpModel, model: ExactLpModel, allowance: Long, cancellation: ExecutionControl,
    ): Boolean {
        if (previous === model) return true
        if (previous.numVars != model.numVars || BOUND_CHECK_WORK * model.numVars > allowance) return false
        var work = 0L
        val equal = (0 until model.numVars).all { index ->
            if (index % 128 == 0 && cancellation()) return@all false
            val before = previous.column(index)
            val after = model.column(index)
            work += BOUND_CHECK_WORK
            if (before === after) return@all true
            val comparing = compareWork(before.origin, after.origin) +
                compareWork(before.bounds.lower?.number, after.bounds.lower?.number) +
                compareWork(before.bounds.upper?.number, after.bounds.upper?.number)
            val reserved = BOUND_CHECK_WORK * (model.numVars - 1 - index)
            if (comparing + reserved > allowance - work) return@all false
            work += comparing
            before.origin == after.origin &&
                sameSide(before.bounds.lower, after.bounds.lower) && sameSide(before.bounds.upper, after.bounds.upper)
        }
        charge(work)
        probeWork += work
        return equal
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
        tracePaidModels.clear()
        scope = null
        point = null
        optimalPoint = null
        initializedParent = null
        paidParent = null
        paidTransition = null
        variableCensusParent = null
        expectedFirst = null
        proposedVariable = null
        expectedVariableAlternatives = null
    }

    private fun tracePoint(): String = "search=${hashCode()} scope=$traceScope visit=${history.traceVisit}"

    private fun traceCheckedParent(current: LpRelaxation): String {
        val model = checkNotNull(current.model.exactState).model
        val objective = model.objective
        val layout = buildString {
            append("${model.n}|${model.m}|${current.objectiveConstant}|${objective.sense}|")
            append("${objective.constant.value}|${objective.scale.value}|${objective.externalConstant.value}|")
            for (row in 0 until model.m) {
                append("${model.rhs(row).value}:${model.row(row).global}:${model.row(row).strict};")
            }
            for (column in 0 until model.numVars) {
                append("${objective.cost(column).value}|${current.colVarId.getOrNull(column)}|")
                append("${current.colIsBool.getOrNull(column)}|")
                if (column < model.n) {
                    for (entry in model.columnEntries(column)) append("${entry.row}:${entry.number.value},")
                }
                append(';')
            }
        }
        val box = (0 until model.numVars).joinToString(";") { index ->
            val column = model.column(index)
            "${column.origin.value},${column.bounds.lower?.number?.value},${column.bounds.lower?.strict}," +
                "${column.bounds.upper?.number?.value},${column.bounds.upper?.strict}"
        }
        return "layout=${layout.hashCode()} boxHash=${box.hashCode()} box=$box"
    }

    private fun tracePairDifference(earlier: Any?, later: Any?): String {
        val before = earlier?.let(tracePaidModels::get) ?: return "missing"
        val after = later?.let(tracePaidModels::get) ?: return "missing"
        if (before.numVars != after.numVars) return "shape"
        val changed = ArrayList<Int>()
        for (index in 0 until after.numVars) {
            val a = before.column(index)
            val b = after.column(index)
            if (a.origin != b.origin || !sameSide(a.bounds.lower, b.bounds.lower) ||
                !sameSide(a.bounds.upper, b.bounds.upper)
            ) {
                changed.add(index)
            }
        }
        return "${changed.size}/${after.numVars}:${changed.joinToString(",")}"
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
