package com.eignex.klause.backtrack.lp

import com.eignex.klause.lp.bounding.LpEngine
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.search.SearchDecision
import com.eignex.klause.solver.search.VarRef
import com.eignex.klause.util.ExecutionControl
import kotlin.math.abs
import kotlin.math.floor

internal class LpNumericalChildOrder(
    private val applyAdvice: Boolean,
    private val observe: (String) -> Unit,
) {
    private var point: LpRelaxation? = null
    private var cutoff = Double.NaN
    private var parentObjective = Double.NaN
    private var objectiveNoise = Double.NaN
    private var attempts = 0
    private var work = 0L
    private var expected: SearchDecision? = null

    fun beginNode(bound: Double) {
        clearPoint()
        cutoff = bound
    }

    fun clearPoint() {
        point = null
        expected = null
    }

    fun record(relaxation: LpRelaxation, objective: Double) {
        val full = objective + relaxation.objectiveConstant.toDouble()
        if (!full.isFinite() || !cutoff.isFinite() || full >= cutoff) return
        point = relaxation
        parentObjective = objective
        objectiveNoise = (abs(objective) + abs(full) + abs(cutoff) + 1.0) * OBJECTIVE_ROUNDING
    }

    fun commit(decision: SearchDecision, cancelled: ExecutionControl) {
        val chosen = expected ?: return
        expected = null
        if (decision == chosen && point != null && !cancelled()) {
            report(if (applyAdvice) "COMMIT_CHANGED" else "COMMIT_WITHHELD_CHANGED")
        }
    }

    fun order(
        engine: LpEngine,
        variable: VarRef.IntVar,
        value: Double,
        alternatives: List<SearchDecision>,
        observedDown: Double?,
    ): List<SearchDecision> {
        val relaxation = point ?: return alternatives
        if (alternatives.size != 2 || attempts >= MAX_ATTEMPTS || engine.params.cancellation()) return alternatives
        val floor = floor(value)
        val fraction = value - floor
        if (!(fraction > FRACTION_TOLERANCE && fraction < 1.0 - FRACTION_TOLERANCE)) return alternatives
        val column = relaxation.intColOf[variable.varId]
        val split = floor.toLong()
        if (column < 0 || !engine.ownsNumericalBranchPoint(relaxation.model)) return alternatives
        val down = SearchDecision.IntAtMost(variable.varId, split)
        val up = SearchDecision.IntAtLeast(variable.varId, split + 1L)
        if (alternatives[0] != down || alternatives[1] != up) return alternatives
        if (observedDown == null) {
            report("HISTORY_UNAVAILABLE")
            return alternatives
        }
        val earned = ((engine.totalSolveWork() - work) / WORK_SHARE - work).coerceAtLeast(0L)
        val allowance = minOf(earned, engine.numericalBranchProbeAllowance(), MAX_WORK)
        if (allowance < MIN_WORK) return alternatives

        attempts++
        report("BOUND_BATCH")
        val bound = engine.checkNumericalUpperBranch(relaxation.model, column, split, allowance) { metrics ->
            work += metrics.work
            metrics.decline?.let { report("BOUND_" + it.name) }
            if (metrics.completed > 0) report("BOUND_CHECKED_CHILD")
        } ?: return alternatives
        val verifiedGain = bound - parentObjective
        if (!verifiedGain.isFinite() || verifiedGain < -objectiveNoise ||
            observedDown - verifiedGain <= objectiveNoise ||
            engine.params.cancellation()
        ) return alternatives
        report("PROPOSAL_CHANGED")
        expected = if (applyAdvice) alternatives[1] else alternatives[0]
        return if (applyAdvice) alternatives.asReversed() else alternatives
    }

    private fun report(stage: String) = observe("NUMERICAL_CHILD_ORDER_" + stage)

    private companion object {
        const val FRACTION_TOLERANCE = 1e-6
        const val OBJECTIVE_ROUNDING = 1e-12
        const val WORK_SHARE = 32L
        const val MIN_WORK = 16_384L
        const val MAX_WORK = 125_000L
        const val MAX_ATTEMPTS = 4
    }
}
