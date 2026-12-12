package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpProjectionStop
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.SimplexSolveControl
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.independentObjectiveComponent
import com.eignex.klause.lp.engine.lowerBoundDouble
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.CheckedLongOverflowException
import com.eignex.util.numbers.saturatedAdd

internal class HarvestObjectiveComponent(val lower: Double?, val work: Long, val pivots: Int)

internal fun LpEngine.tryHarvestObjectiveComponent(
    model: LpModel,
    token: ExecutionControl,
    workLimit: Long,
    pivotLimit: Int,
): HarvestObjectiveComponent? {
    if (retainedRootEnabled || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
        model.exactState != null || (!numericalDeductions && problem.semantics.relaxesFeasibility)
    ) return null
    val available = token.admission?.quotaAvailable ?: return null
    val work = minOf(workLimit.takeIf { it > 0L } ?: available, available) / 2L
    val pivots = if (pivotLimit > 0) pivotLimit else
        SimplexSolveControl.defaultPivotLimit(model.m, model.numVars).coerceAtMost(Int.MAX_VALUE.toLong()).toInt()
    // Keep room for ordinary fallback and avoid graph construction when the scan alone cannot fit.
    if (pivots < 2 || work / 4L < 4L * model.extent() || token()) return null
    return HarvestComponentQuery(this, token, work, pivots / 2).run(model)
}

private class HarvestComponentQuery(
    private val engine: LpEngine,
    private val token: ExecutionControl,
    private val offer: Long,
    private val pivotLimit: Int,
) {
    private var spent = 0L
    private var pivots = 0
    private var outcome = "SHAPE"

    fun run(model: LpModel): HarvestObjectiveComponent {
        val timer = LpPhaseTimer(engine.sink.lp.certificationObserver(LpRoute.ROOT),
            LpSolvePhase.HARVEST_OBJECTIVE_COMPONENT)
        try {
            val part = prepare(model)
            val point = part?.let(::solve)
            val lower = if (part != null && point != null) checked(part, point) else null
            if (point != null) outcome = if (lower != null) "BOUND" else "CHECK_DECLINED"
            return HarvestObjectiveComponent(lower, spent, pivots)
        } catch (_: CheckedLongOverflowException) {
            outcome = "SCALAR_WIDTH"
            return HarvestObjectiveComponent(null, spent, pivots)
        } finally {
            timer.finish(outcome, spent, pivots)
        }
    }

    private fun prepare(model: LpModel): LpModel? {
        val projection = LpProjectionMeter(offer / 4L, 16L * 1024 * 1024, token)
        return try {
            model.independentObjectiveComponent(projection)
        } catch (_: LpProjectionStop) {
            outcome = "PREPARATION_STOP"
            null
        } finally {
            charge(projection.work)
        }
    }

    private fun solve(model: LpModel): FloatLpResult? {
        val setup = 2L * LpScalingView.constructionWorkBound(model) + model.extent() * LpNodeOverhead.SETUP
        val solveLimit = (offer - spent - setup) / 2L
        if (solveLimit <= 0L || token()) {
            outcome = "PREPARATION_STOP"
            return null
        }
        charge(setup)
        val solver = engine.dualSimplex(model, token, solveLimit, pivotLimit)
        return solver.use {
            val result = try {
                solver.solvePrimal()
            } finally {
                pivots = solver.lastMetrics.pivots
                spent = saturatedAdd(spent, engine.observeRootSolve(solver))
            }
            outcome = solver.lastTermination?.name ?: "INCOMPLETE"
            result?.takeIf { it.optimal && solver.lastMetrics.workOps <= solveLimit && !token() }
        }
    }

    private fun checked(model: LpModel, point: FloatLpResult): Double? {
        val work = offer - spent
        if (work <= 0L || token()) return null
        if (engine.numericalDeductions) {
            val check = model.extent() * LpNodeOverhead.EXACT
            if (check > work) return null
            charge(check)
            return FloatDeductionCertificate.of(model, point.duals)?.lowerBound?.takeUnless { token() }
        }
        val defaults = engine.solveContext.reconstructionLimits
        val checked = certifyLpBoundOnly(model, point.duals, defaults.copy(maxWork = minOf(defaults.maxWork, work)),
            token, engine.rootCertificationObserver(), engine.solveContext.certificationPolicy)
        charge(checked.metrics.work)
        val value = checked.bound?.value?.takeUnless { token() } ?: return null
        val integer = if (model.hasIntegralObjective()) value.ceilLong()?.let(BigFraction::ofLong) else null
        return (integer ?: value).lowerBoundDouble()
    }

    private fun charge(work: Long) {
        spent = saturatedAdd(spent, work)
        token.charge(work)
        engine.noteRootOverhead(work)
    }
}
