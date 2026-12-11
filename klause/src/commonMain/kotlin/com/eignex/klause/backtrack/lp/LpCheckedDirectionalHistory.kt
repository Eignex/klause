package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProbeDirections
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.floor

internal class LpCheckedDirectionalHistory(
    private val apply: Boolean,
    private val observe: (String) -> Unit,
    private val charge: (Long) -> Unit,
    private val censusOwner: ((LpModel) -> Boolean)? = null,
) {
    private class CensusDecision(val first: SearchDecision, val nextSide: Boolean?)

    private val history = LpDirectionalHistory(::report, charge = charge)
    private var scope: LpRelaxation? = null
    private var point: LpRelaxation? = null
    private var optimalPoint: LpRelaxation? = null
    private var initializedParent: Any? = null
    private var probeWork = 0L
    private var probesRetired = false
    private var scopeCutoff = Double.NaN
    private var cutoff = Double.NaN
    private var expectedFirst: SearchDecision? = null
    private var censusScalarPoint: LpRelaxation? = null
    private var censusDecision: CensusDecision? = null
    private var censusNodeStop: String? = null

    fun beginNode(depth: Int, bound: Double) {
        cutoff = bound
        expectedFirst = null
        point = null
        optimalPoint = null
        censusScalarPoint = null
        censusDecision = null
        censusNodeStop = null
        history.beginNode(depth)
    }

    fun recordOptimum(relaxation: LpRelaxation) {
        optimalPoint = relaxation
    }

    fun recordCensusScalarPoint(relaxation: LpRelaxation?) {
        if (censusOwner != null) censusScalarPoint = relaxation
    }

    fun record(relaxation: LpRelaxation, bound: Double) {
        val state = relaxation.model.exactState ?: return
        if (!bound.isFinite() || !cutoff.isFinite()) return
        val owns = censusOwner
        if (owns != null) {
            point = null
            report("BOUND")
            if (censusScalarPoint !== relaxation || !owns(relaxation.model)) {
                report("BOUND_WITHOUT_LIVE_SCALAR_POINT")
                noteNodeStop("BOUND_WITHOUT_LIVE_POINT")
                return
            }
            if (optimalPoint === relaxation) {
                report("BOUND_WITH_OPTIMUM")
                noteNodeStop("BOUND_HAS_OPTIMUM")
                return
            }
            report("BOUND_WITHOUT_OPTIMUM")
        }
        charge(4L)
        val previous = scope
        val difference = previous?.let { scopeDifference(it, relaxation) }
        if (previous == null || difference != null) {
            if (owns != null && history.hasPendingObservation) {
                report("CHILD_SCOPE_CHANGED_${difference ?: "INITIAL_SCOPE"}")
            }
            history.clear(report = previous != null)
            scope = relaxation
            scopeCutoff = cutoff
        }
        point = relaxation
        history.record(bound, state.boundSnapshotIdentity)
    }

    private fun scopeDifference(previous: LpRelaxation, next: LpRelaxation): String? {
        val a = previous.model.exactState ?: return "MISSING_STATE"
        val b = next.model.exactState ?: return "MISSING_STATE"
        when {
            a.baseModel !== b.baseModel -> return "MODEL"
            a.rows !== b.rows -> return "ROWS"
            a.model.objective !== b.model.objective -> return "OBJECTIVE"
            previous.objectiveConstant != next.objectiveConstant -> return "OBJECTIVE_CONSTANT"
            scopeCutoff != cutoff -> return "CUTOFF"
        }
        if (previous.colVarId !== next.colVarId) {
            charge(next.colVarId.size.toLong())
            if (!previous.colVarId.contentEquals(next.colVarId)) return "VARIABLE_MAPPING"
        }
        if (previous.colIsBool === next.colIsBool) return null
        charge(next.colIsBool.size.toLong())
        return "VARIABLE_KIND".takeUnless { previous.colIsBool.contentEquals(next.colIsBool) }
    }

    fun branch(variable: VarRef, value: Double) {
        if (scope != null && censusOwner == null) history.branch(variable, if (point != null) value else Double.NaN)
    }

    fun commit(decision: SearchDecision, depth: Int) {
        if (scope != null && censusOwner == null) history.commit(decision, depth)
    }

    fun recordChargedDecision(decision: SearchDecision, cancelled: ExecutionControl, depth: () -> Int) {
        val owns = censusOwner
        if (owns != null) {
            if (scope != null) history.commit(decision, depth())
            val census = censusDecision ?: return
            censusDecision = null
            val current = point?.model ?: return
            if (decision !== census.first || cancelled() || !owns(current)) return
            report("ORDINARY_CHARGED")
            if (census.nextSide != null) {
                report("OPPOSITE_CHARGED")
                val side = if (census.nextSide) "UP" else "DOWN"
                when (decision) {
                    is SearchDecision.IntAtMost -> report("OPPOSITE_I${decision.variable}_0_$side")
                    is SearchDecision.IntAtLeast -> report("OPPOSITE_I${decision.variable}_0_$side")
                    is SearchDecision.Bool -> report("OPPOSITE_B${decision.literal ushr 1}_0_$side")
                    else -> Unit
                }
            }
            return
        }
        val expected = expectedFirst ?: return
        expectedFirst = null
        if (decision === expected && !cancelled()) report(if (apply) "SIDE_COMMIT_CHANGED" else "SIDE_COMMIT_WITHHELD")
    }

    fun order(
        engine: LpEngine, variable: VarRef, value: Double, alternatives: List<SearchDecision>,
        allowCensus: Boolean = true,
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
        if (censusOwner != null) {
            if (allowCensus && split == 0.0 && engine.params.lpPlan.bounding && !engine.params.lpPlan.lbTreeSearch) {
                observeCensusOrder(variable, value, first, firstIsUp)
            }
            return alternatives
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

    fun observeCensusOrder(variable: VarRef, value: Double, first: SearchDecision, firstIsUp: Boolean) {
        val fraction = value - floor(value)
        if (fraction <= 1e-6 || fraction >= 1.0 - 1e-6) return
        history.branch(variable, value)
        report("ELIGIBLE_ORDINARY_SPLIT")
        val preferred = history.preferSeparatedSmallerGain(variable, value)
        if (preferred != null) report("RELIABLE_ORDINARY_COMPARISON")
        censusDecision = CensusDecision(first, preferred?.takeIf { it != firstIsUp })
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
        engine: LpEngine, current: LpRelaxation, variable: VarRef, value: Double,
    ) {
        val anchor = current.model.exactState?.boundSnapshotIdentity ?: return
        if (initializedParent === anchor || engine.params.cancellation()) return
        val earned = ((engine.totalSolveWork() - probeWork) / WORK_SHARE - probeWork).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK) - TARGET_WORK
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
        val checked = engine.checkNumericalBranch(current.model, column, split, allowance, missing) { metrics ->
            probeWork += metrics.work
            metrics.decline?.let { report("PROBE_DECLINE_" + it.name) }
        } ?: return
        if (!engine.ownsCheckedBranchPoint(current.model) || engine.params.cancellation()) return
        checked.down?.let { history.recordProbe(variable, value, false, it, anchor) }
        checked.up?.let { history.recordProbe(variable, value, true, it, anchor) }
    }

    fun noteNodeStop(reason: String) {
        if (censusOwner != null && history.hasPendingObservation && censusNodeStop == null) censusNodeStop = reason
    }

    fun finishNode() {
        if (censusOwner != null && history.hasPendingObservation) {
            report("CHILD_MISSING_${censusNodeStop ?: "UNATTRIBUTED"}")
        }
        history.finishNode()
    }

    fun infeasible() {
        point = null
        optimalPoint = null
        censusScalarPoint = null
        censusDecision = null
        history.infeasible()
    }

    fun clear() {
        if (scope != null) history.clear()
        scope = null
        point = null
        optimalPoint = null
        censusScalarPoint = null
        censusDecision = null
        initializedParent = null
        expectedFirst = null
    }

    private fun report(stage: String) =
        observe((if (censusOwner == null) "NUMERICAL_CHECKED_HISTORY_" else "FINITE_BOUND_CENSUS_") + stage)

    private companion object {
        const val WORK_SHARE = 32L
        const val TARGET_WORK = 8L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
    }
}
