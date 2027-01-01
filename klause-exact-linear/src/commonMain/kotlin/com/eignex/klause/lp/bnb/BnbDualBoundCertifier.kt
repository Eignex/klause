package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbNode
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.cancelledNodeLp
import com.eignex.klause.lp.certificationObserver
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.solve
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.util.numbers.BigFraction

// Exact-capable dual-bound certifier extending [BnbFloatDualBoundCertifier]: in numerical mode it
// delegates to the float certifier with zero exact escalation; in exact mode it escalates from
// Neumaier-Shcherbina / Int128 safe bounds to `certifyLpBoundOnly`.
@InternalKlauseApi
class BnbDualBoundCertifier(
    override val solveContext: LpSolveContext,
    override val numericalMode: Boolean,
    sink: SolveStatsSink,
    objectiveConstant: Long = 0L,
    retainCitations: Boolean = false,
    useContinuousNonIntegralBound: Boolean = false,
    private val roundExactIntegralBound: Boolean = true,
) : BnbFloatDualBoundCertifier(
    solveContext = solveContext,
    sink = sink,
    objectiveConstant = objectiveConstant,
    retainCitations = retainCitations,
    useContinuousNonIntegralBound = useContinuousNonIntegralBound,
) {
    @Suppress("ReturnCount")
    fun computeExactDualBound(
        workingModel: LpModel?,
        duals: DoubleArray,
        stop: ExecutionControl,
        route: LpRoute = LpRoute.NODE,
    ): Pair<Double, BigFraction?> {
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        val observer = sink.lp.certificationObserver(route)
        val tight = certifiedTightObjectiveLowerBound(workingModel, duals, observer, solveContext.certificationPolicy)
        if (tight != null && tight.isFinite()) {
            val baseExact = BigFraction.ofDouble(tight)
            if (baseExact != null) {
                val exact = if (objectiveConstant != 0L) {
                    baseExact + BigFraction.ofLong(objectiveConstant)
                } else {
                    baseExact
                }
                return exact.toOutwardLowerDouble() to exact
            }
        }
        val boundOnly = certifyLpBoundOnly(
            workingModel,
            duals,
            solveContext.reconstructionLimits(workingModel, solveCertificationWork(0L, 0L, stop)),
            stop,
            observer,
            solveContext.certificationPolicy,
            tuning = solveContext.tuning,
        ).bound?.value ?: return Double.NEGATIVE_INFINITY to null
        val fullExact = if (objectiveConstant != 0L) {
            boundOnly + BigFraction.ofLong(objectiveConstant)
        } else {
            boundOnly
        }
        val rounded = if (roundExactIntegralBound && workingModel.hasIntegralObjective()) {
            fullExact.ceilLongOrNull()?.let(BigFraction::ofLong) ?: fullExact
        } else {
            fullExact
        }
        return rounded.toOutwardLowerDouble() to rounded
    }

    override fun computeDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        hasObjective: Boolean,
        stop: ExecutionControl,
        route: LpRoute,
    ): Pair<Double, BigFraction?> {
        if (!hasObjective) return 0.0 to (if (numericalMode) null else BigFraction.ZERO)
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        return if (numericalMode) {
            computeNumericalDualBound(workingModel, res, stop, route) to null
        } else {
            computeExactDualBound(workingModel, res.duals, stop, route)
        }
    }
}

// Solves a node LP in exact mode through `LpScopedSolver.solve`, escalating undecided verdicts to an
// exact dual-bound check on a float solve before falling back to the inherited node bound.
@Suppress("LongParameterList", "ReturnCount")
@InternalKlauseApi
inline fun solveExactNodeLp(
    driver: BnbNodeLpDriver,
    certifier: BnbDualBoundCertifier,
    node: BnbNode,
    warm: Basis?,
    numColumns: Int,
    claim: LpClaim,
    sink: SolveStatsSink,
    stop: ExecutionControl,
    onQuery: () -> Unit = {},
    onRefutation: () -> Unit = {},
    fallback: (floatRes: FloatLpResult?, iters: Int) -> BnbNodeLpResult.Optimal,
): BnbNodeLpResult {
    onQuery()
    val observer = sink.lp.certificationObserver(LpRoute.NODE)
    val certified = driver.solver.solve(
        warm = warm,
        token = stop,
        observer = observer,
        claim = claim,
    )
    val iters = driver.solver.lastMetrics.pivots
    stop.charge(maxOf(1L, iters.toLong()))
    sink.lp.observeEngineCost(LpRoute.NODE, driver.solver.lastMetrics)
    if (certified == null) {
        return if (stop()) cancelledNodeLp(iters) else fallback(null, iters)
    }
    return when (certified.verdict) {
        LpVerdict.INFEASIBLE -> {
            onRefutation()
            sink.lp.observeInfeasiblePrune()
            BnbNodeLpResult.Infeasible(exactCertified = true, evidence = certified, iterations = iters)
        }
        LpVerdict.UNBOUNDED -> {
            val primal = certified.witness?.primal?.let { pt -> DoubleArray(numColumns) { pt[it].toDouble() } }
                ?: certified.float?.primal
                ?: DoubleArray(numColumns)
            BnbNodeLpResult.Unbounded(primal, DoubleArray(numColumns), iters)
        }
        LpVerdict.ATTAINED_OPTIMUM, LpVerdict.CERTIFIED_BOUND, LpVerdict.FEASIBLE -> {
            val exactPt = certified.witness?.primal
            val primal = exactPt?.let { pt -> DoubleArray(numColumns) { pt[it].toDouble() } }
                ?: certified.float?.primal
                ?: DoubleArray(numColumns)
            val exactBound = certified.bound?.value
            val lowerDouble = exactBound?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY
            val objDouble = certified.witness?.objective?.toDouble() ?: exactBound?.toDouble() ?: lowerDouble
            BnbNodeLpResult.Optimal(
                objective = objDouble,
                certifiedBound = lowerDouble,
                exactBound = exactBound,
                primal = primal,
                duals = certified.float?.duals ?: DoubleArray(0),
                basis = certified.float?.basis,
                iterations = iters,
                exactEvidence = certified,
            )
        }
        else -> {
            val (_, floatRes) = driver.solveCurrentFloat(node, null, stop)
            val workingModel = driver.solver.state.ownerWorkingModel()
            if (workingModel != null && floatRes != null) {
                val (lowerDouble, exactBound) = certifier.computeExactDualBound(workingModel, floatRes.duals, stop)
                if (exactBound != null) {
                    return floatRes.toNodeLp(lowerDouble, exactBound, iters)
                }
            }
            fallback(floatRes, iters)
        }
    }
}
