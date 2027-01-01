package com.eignex.klause.lp.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.bnb.BnbNodeLpResult
import com.eignex.klause.bnb.cancelledNodeLp
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatSolveContext
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveObserver
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.sumDown
import com.eignex.klause.util.outwardAddUpper
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.nextDown
import kotlin.math.nextUp

// The node LP's float optimum under a bound its caller derived from the duals.
@InternalKlauseApi
fun FloatLpResult.toNodeLp(
    certifiedBound: Double,
    exactBound: BigFraction?,
    iterations: Int,
    objective: Double = this.objective,
) = BnbNodeLpResult.Optimal(objective, certifiedBound, exactBound, primal, duals, basis, iterations)

// Shared float dual-bound certifier and certificate cache for branch-and-bound LP adapters.
//
// Certifies bounds strictly through `FloatDeductionCertificate` (with zero exact escalation), caches
// the last node's certificate for reduced-cost fixing, and caches objective integrality keyed on
// `(baseModel, objective)` to avoid repeated scans.
@InternalKlauseApi
open class BnbFloatDualBoundCertifier(
    open val solveContext: LpFloatSolveContext,
    protected val sink: SolveStatsSink,
    val objectiveConstant: Long = 0L,
    private val retainCitations: Boolean = false,
    private val useContinuousNonIntegralBound: Boolean = false,
) {
    open val numericalMode: Boolean get() = true
    private var lastNodeCertModel: LpModel? = null
    private var lastNodeCertDuals: DoubleArray? = null
    private var lastNodeCert: FloatDeductionCertificate? = null
    private var cachedIntegralBaseModel: ExactLpModel? = null
    private var cachedIntegralObjectiveRef: ExactLpObjective? = null
    private var cachedIntegralObjectiveValue: Boolean? = null

    fun floatCertificate(
        workingModel: LpModel,
        duals: DoubleArray,
        stop: ExecutionControl,
        observer: LpSolveObserver? = null,
        useCache: Boolean = true,
    ): FloatDeductionCertificate? {
        if (useCache && observer == null && lastNodeCertModel === workingModel && lastNodeCertDuals === duals) {
            return lastNodeCert
        }
        val state = workingModel.exactState
        val baseModel = state?.baseModel
        val objRef = state?.model?.objective
        val knownIntegral = if (baseModel != null && baseModel === cachedIntegralBaseModel &&
            objRef === cachedIntegralObjectiveRef
        ) {
            cachedIntegralObjectiveValue
        } else {
            null
        }
        val cert = FloatDeductionCertificate.of(
            workingModel,
            duals,
            observer,
            feasibilityTolerance = solveContext.feasibilityTolerance,
            cancellation = stop,
            retainCitations = retainCitations,
            knownIntegralObjective = knownIntegral,
        )
        if (useCache) {
            lastNodeCertModel = workingModel
            lastNodeCertDuals = duals
            lastNodeCert = cert
        }
        if (cert != null && knownIntegral == null && baseModel != null && objRef != null) {
            cachedIntegralBaseModel = baseModel
            cachedIntegralObjectiveRef = objRef
            cachedIntegralObjectiveValue = cert.isIntegralObjective()
        }
        return cert
    }

    fun computeNumericalDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        stop: ExecutionControl,
        route: LpRoute = LpRoute.NODE,
    ): Double {
        if (workingModel == null) return Double.NEGATIVE_INFINITY
        val observer = sink.lp.solveObserver(route)
        val cert = floatCertificate(workingModel, res.duals, stop, observer = observer, useCache = true)
            ?: return Double.NEGATIVE_INFINITY
        val raw = if (useContinuousNonIntegralBound && !cert.isIntegralObjective()) {
            cert.continuousLowerBound
        } else {
            cert.roundedLowerBound
        }
        val full = if (objectiveConstant != 0L) sumDown(raw, objectiveConstant) else raw
        return if (full.isFinite()) full else Double.NEGATIVE_INFINITY
    }

    open fun computeDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        hasObjective: Boolean,
        stop: ExecutionControl,
        route: LpRoute = LpRoute.NODE,
    ): Pair<Double, BigFraction?> {
        if (!hasObjective) return 0.0 to null
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        return computeNumericalDualBound(workingModel, res, stop, route) to null
    }

    fun clearCache() {
        lastNodeCertModel = null
        lastNodeCertDuals = null
        lastNodeCert = null
        cachedIntegralBaseModel = null
        cachedIntegralObjectiveRef = null
        cachedIntegralObjectiveValue = null
    }
}

// Adjusts a float dual lower bound outward by `sum(|y_i| * rowSlack[i])` so bounds derived from
// unwidened source rows remain valid under per-row tolerance slack.
@InternalKlauseApi
@Suppress("ReturnCount")
fun relaxedDualBound(
    workingModel: LpModel,
    cert: FloatDeductionCertificate,
    rowSlack: DoubleArray?,
): Double? {
    if (rowSlack == null) return cert.roundedLowerBound
    if (rowSlack.size != workingModel.m) return null
    var slackPenalty = 0.0
    for (i in 0 until workingModel.m) {
        val slack = rowSlack[i]
        if (slack <= 0.0) continue
        val y = cert.multiplier(i)
        // A cited row with zero multiplier came from an unrelaxed implied bound on an open column.
        if (y == 0.0) {
            if (cert.dualNonzeroRow(i)) return null
            continue
        }
        if (!slack.isFinite()) return null
        val term = (abs(y) * slack).nextUp()
        if (!term.isFinite()) return null
        slackPenalty = outwardAddUpper(slackPenalty, term)
        if (!slackPenalty.isFinite()) return null
    }
    val integral = cert.isIntegralObjective()
    val base = if (integral) cert.lowerBound else cert.continuousLowerBound
    val relaxed = if (slackPenalty > 0.0) (base - slackPenalty).nextDown() else base
    if (!relaxed.isFinite()) return null
    return if (integral) ceil(relaxed).let { if (it == 0.0) 0.0 else it } else relaxed
}

// Shared float node-LP termination interpreter for both finite and spatial B&B adapters.
@InternalKlauseApi
@Suppress("LongParameterList")
inline fun interpretFloatNodeLp(
    driver: BnbNodeLpDriver,
    certifier: BnbFloatDualBoundCertifier,
    term: LpFloatTermination?,
    floatRes: FloatLpResult?,
    iters: Int,
    numColumns: Int,
    hasObjective: Boolean,
    objectiveConstant: Double,
    stop: ExecutionControl,
    onInfeasible: (iters: Int) -> BnbNodeLpResult,
    fallback: (floatRes: FloatLpResult?, iters: Int) -> BnbNodeLpResult.Optimal,
): BnbNodeLpResult {
    val workingModel = driver.solver.state.ownerWorkingModel()
    return when (term) {
        LpFloatTermination.INFEASIBLE_CANDIDATE -> onInfeasible(iters)
        LpFloatTermination.OPTIMAL_CANDIDATE -> {
            val res = floatRes ?: return fallback(null, iters)
            val (certBound, exactBound) = certifier.computeDualBound(workingModel, res, hasObjective, stop)
            res.toNodeLp(certBound, exactBound, iters, objective = res.objective + objectiveConstant)
        }
        LpFloatTermination.UNBOUNDED_CANDIDATE -> {
            val recession = driver.lastFloatRecession
            val primal = recession?.point?.primal ?: floatRes?.primal ?: DoubleArray(numColumns)
            val ray = recession?.direction ?: DoubleArray(numColumns)
            BnbNodeLpResult.Unbounded(primal, ray, iters)
        }
        LpFloatTermination.CANCELLED -> cancelledNodeLp(iters)
        else -> if (stop()) cancelledNodeLp(iters) else fallback(floatRes, iters)
    }
}
