package com.eignex.klause.lp.bounding

import com.eignex.klause.lp.engine.ComponentLpSolver
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertifier
import com.eignex.klause.lp.engine.LpComponentAdmission
import com.eignex.klause.lp.engine.LpComponentShape
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPhaseTimer
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpProjectionStop
import com.eignex.klause.lp.engine.LpScalingView
import com.eignex.klause.lp.engine.LpSolvePhase
import com.eignex.klause.lp.engine.ReconstructionLimits
import com.eignex.klause.lp.engine.SimplexSolveControl
import com.eignex.klause.lp.engine.acceptNullable
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.componentLpSolverOrNull
import com.eignex.klause.lp.engine.componentShare
import com.eignex.klause.lp.engine.newPersistentLpSolver
import com.eignex.klause.lp.engine.reconstructCertificate
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

internal class IndependentRootLp(
    val result: FloatLpResult?,
    val exactLower: BigFraction?,
    val floatLower: Double?,
    private val work: Long,
    private val pivots: Int,
) {
    fun remainingWork(limit: Long): Long = if (limit == 0L) 0L else (limit - work).coerceAtLeast(1L)

    fun remainingPivots(model: LpModel, limit: Int): Int =
        (rootPivotLimit(model, limit) - pivots).coerceAtLeast(1)
}

internal fun LpEngine.tryIndependentRootLp(
    model: LpModel,
    cancellation: ExecutionControl,
    workLimit: Long,
    pivotLimit: Int,
    harvest: Boolean = false,
): IndependentRootLp? {
    if (params.lpPlan.componentOwnership || problem.numRealVars != 0 || problem.intBounds.hasOpenSides ||
        (!numericalDeductions && problem.semantics.relaxesFeasibility)
    ) return null
    val entries = (model.doubleView?.colPtr ?: model.csc.colPtr)[model.n]
    if (componentReuseInspection(model.n, model.m, entries) != null) return null
    val containingWork = rootPumpRemainingWork() ?: return null
    // Keep an ordinary solve available if admission, a child solve or the parent check declines.
    val offer = minOf(containingWork, workLimit.takeIf { it > 0L } ?: containingWork,
        cancellation.admission?.quotaAvailable ?: containingWork) / 2L
    if (offer <= model.extent() * LpNodeOverhead.BUILD || cancellation()) return null
    return IndependentRootQuery(this, model, cancellation, offer, rootPivotLimit(model, pivotLimit) / 2, harvest).run()
}

private class IndependentRootQuery(
    private val engine: LpEngine,
    private val model: LpModel,
    private val token: ExecutionControl,
    private val offer: Long,
    private val pivotLimit: Int,
    private val harvest: Boolean,
) {
    private val projection = LpProjectionMeter(
        workLimit = componentReusePreparationWork(offer / 2L),
        allocationLimit = ROOT_COMPONENT_STORAGE,
        cancellation = token,
    )
    private var outcome = "SHAPE"
    private var spent = 0L
    private var pivots = 0
    private var children = 0
    private var reservedScaling = 0L
    private var initialScaling = 0L

    fun run(): IndependentRootLp {
        val timer = LpPhaseTimer(engine.sink.lp.certificationObserver(LpRoute.ROOT), LpSolvePhase.INDEPENDENT_ROOT_QUERY)
        try {
            val point = prepare()?.use(::solve)
            val checked = point?.let(::check)
            if (point != null && checked == null) outcome = "CHECK_DECLINED"
            return IndependentRootLp(point.takeIf { checked != null }, checked?.exactLower, checked?.floatLower,
                spent, pivots)
        } finally {
            val purpose = if (harvest) "HARVEST" else "SEARCH"
            timer.finish("${purpose}_$outcome", spent, pivots, children)
        }
    }

    private fun prepare(): ComponentLpSolver? = try {
        if (harvest) projection.reserve(model.m.toLong(), 0L, matrix = false)
        if (harvest && model.rowStrict.any { it }) null else componentLpSolverOrNull(
            model, token, projection,
            engine = { part, childToken, rowOnlyRows ->
                // Construction and a possible unscaled rebuild compete with projection before the solve.
                val scaling = 2L * LpScalingView.constructionWorkBound(part)
                projection.reserve(part.extent() * LpNodeOverhead.SETUP + scaling, 0L, matrix = false)
                reservedScaling += scaling
                newPersistentLpSolver(part, childToken, factory = engine.solveContext.engineFactory,
                    pricing = engine.pricingOptions.componentShare(part.n, model.n, rowOnlyRows)).also { child ->
                    initialScaling += child.takePendingPreparationWork()
                }
            },
            component = { parent, parts, solvers, isolated ->
                // The complete point, duals and basis are copied into parent coordinates before publication.
                projection.reserve(8L * parent.n + 8L * parent.m + 16L * parts.size,
                    16L * (parent.n.toLong() + parent.m) + 32L * parts.size, matrix = false)
                ComponentLpSolver(parent, parts, solvers, isolated, engine.numericalDeductions)
            },
            accept = object : LpComponentAdmission {
                override val ownerMergeWork = componentReuseMergeWork()

                override fun accepts(shape: LpComponentShape): Boolean {
                    outcome = componentReuseAdmission(shape)
                    return outcome == "ADMITTED"
                }
            },
        )
    } catch (_: LpProjectionStop) {
        outcome = "PREPARATION_STOP"
        null
    } finally {
        charge(projection.work - reservedScaling + initialScaling)
    }

    private fun solve(component: ComponentLpSolver): FloatLpResult? {
        val limit = (offer - projection.work) / 2L
        if (token() || limit <= 0L) {
            outcome = "PREPARATION_STOP"
            return null
        }
        component.queryAllowance = LpFloatAllowance(limit, pivotLimit.coerceAtLeast(1))
        return try {
            component.solve()?.takeIf { it.optimal && component.lastMetrics.workOps <= limit && !token() }.also {
                outcome = if (it != null) "OPTIMAL" else component.lastTermination?.name ?: "INCOMPLETE"
            }
        } finally {
            val metrics = component.lastMetrics
            pivots = metrics.pivots
            children = metrics.componentSolves
            spent = saturatedAdd(spent, engine.observeRootSolve(component, metrics.copy(preparationOps = 0L)))
            charge(metrics.preparationOps)
        }
    }

    private fun check(point: FloatLpResult): IndependentRootCheck? {
        val workLimit = offer - spent
        if (workLimit <= 0L || token()) return null
        if (engine.numericalDeductions) {
            val work = model.extent() * LpNodeOverhead.EXACT
            if (work > workLimit) return null
            charge(work)
            val lower = FloatDeductionCertificate.of(model, point.duals)?.lowerBound ?: return null
            return IndependentRootCheck(floatLower = lower).takeUnless { token() }
        }

        val policy = engine.solveContext.certificationPolicy
        val defaults = ReconstructionLimits()
        val limits = defaults.copy(maxWork = minOf(defaults.maxWork, workLimit))
        val checked = if (harvest) {
            // A complete float candidate alone cannot replace a harvest feasibility check under exact semantics.
            reconstructCertificate(model, point.primal, point.duals, point.basis, cancellation = token, limits = limits)
        } else {
            certifyLpBoundOnly(model, point.duals, limits, token, engine.rootCertificationObserver(), policy)
        }
        charge(checked.metrics.work)
        if (token() || (harvest && policy.acceptNullable(LpCertifier.EXACT_POINT, checked.witness) == null)) return null
        val bound = when {
            !harvest -> checked.bound
            checked.boundUsesBasis -> policy.acceptNullable(LpCertifier.EXACT_BASIS, checked.bound)
            else -> policy.acceptNullable(LpCertifier.RATIONAL, checked.bound)
        }
        return IndependentRootCheck(exactLower = bound?.value).takeIf { harvest || it.exactLower != null }
    }

    private fun charge(work: Long) {
        spent = saturatedAdd(spent, work)
        token.charge(work)
        engine.noteRootOverhead(work)
    }
}

private class IndependentRootCheck(val exactLower: BigFraction? = null, val floatLower: Double? = null)

private fun rootPivotLimit(model: LpModel, limit: Int): Int =
    if (limit > 0) limit else SimplexSolveControl.defaultPivotLimit(model.m, model.numVars)
        .coerceAtMost(Int.MAX_VALUE.toLong()).toInt()

private const val ROOT_COMPONENT_STORAGE = 16L * 1024 * 1024
