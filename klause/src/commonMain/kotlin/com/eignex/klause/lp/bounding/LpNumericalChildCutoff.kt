package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.solver.objective.floorDouble
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.subExact

internal class LpNumericalChildCutoff(
    private val parent: LpRelaxation,
    private val column: Int,
    private val upper: Boolean,
    private val endpoint: Long,
    private val lowerBound: Double,
    private val apply: Boolean,
    private val observe: (String) -> Unit,
) {
    fun canPrepare(engine: LpEngine): Boolean {
        observe("EARLY_OFFER")
        val quote = 12L * parent.model.numVars + LpNodeOverhead.EDIT * parent.model.extent()
        if (quote > engine.numericalBranchProbeAllowance()) {
            observe("EARLY_FUNDING_DECLINED")
            return false
        }
        if (!engine.ownsNumericalBranchPoint(parent.model)) {
            observe("EARLY_OWNER_DECLINED")
            return false
        }
        return true
    }

    fun applyTo(engine: LpEngine, child: LpRelaxation, cutoff: Double, cancellation: ExecutionControl): Boolean {
        observe("LP_CHECK")
        if (!engine.numericalDeductions || !cutoff.isFinite() || cancellation()) return false
        val before = parent.model.exactState ?: return false
        val after = child.model.exactState ?: return false
        if (before.baseModel !== after.baseModel || before.rows !== after.rows ||
            before.model.objective !== after.model.objective || child.objectiveConstant != parent.objectiveConstant
        ) {
            observe("SCOPE_DECLINED")
            return false
        }
        val quote = 12L * before.model.numVars
        if (quote > engine.numericalBranchProbeAllowance()) {
            observe("FUNDING_DECLINED")
            return false
        }
        engine.noteNodeOverhead(quote)
        if (!parent.colVarId.contentEquals(child.colVarId) || !parent.colIsBool.contentEquals(child.colIsBool)) {
            observe("SCOPE_DECLINED")
            return false
        }
        for (index in 0 until before.model.numVars) {
            if (index % 128 == 0 && cancellation()) return false
            val a = before.model.column(index)
            val b = after.model.column(index)
            if (a.origin != b.origin || !implies(b.bounds.lower, a.bounds.lower, false) ||
                !implies(b.bounds.upper, a.bounds.upper, true)
            ) {
                observe("SCOPE_DECLINED")
                return false
            }
        }
        val target = after.model.column(column)
        val origin = target.origin.exactLong() ?: return false
        val side = if (upper) target.bounds.upper else target.bounds.lower
        val relative = try {
            subExact(endpoint, origin)
        } catch (_: ArithmeticException) {
            return false
        }
        val edge = side?.number?.value ?: return false
        val threshold = BigFraction.ofLong(relative)
        if ((upper && edge > threshold) || (!upper && edge < threshold)) {
            observe("SIDE_DECLINED")
            return false
        }
        val full = (BigFraction.ofDouble(lowerBound) ?: return false) + BigFraction.ofLong(parent.objectiveConstant)
        val activeCutoff = engine.sourceObjectiveCutoff(child, cutoff) ?: return false
        if (full < activeCutoff || cancellation()) {
            observe("CUTOFF_DECLINED")
            return false
        }
        observe(if (apply) "PRUNED" else "WITHHELD")
        if (!apply) return false
        engine.recordPruneBound(full.floorDouble())
        engine.sink.lp.observePrune()
        LpClaim.BOUND.consumed(engine.sink.lp.certificationObserver(LpRoute.NODE))
        return true
    }

    private fun implies(child: ExactLpSide?, parent: ExactLpSide?, upper: Boolean): Boolean {
        if (parent == null || child == parent) return true
        if (child == null) return false
        val order = child.number.value.compareTo(parent.number.value)
        return if (order == 0) !parent.strict || child.strict else if (upper) order < 0 else order > 0
    }
}
