package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatFarkasCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.lp.lp
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.sumDown
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.nextDown
import kotlin.math.nextUp

// Shared dual-bound certifier and certificate cache for branch-and-bound LP adapters.
//
// In numerical mode, certifies bounds strictly through `FloatDeductionCertificate` (with zero exact
// escalation), caches the last node's certificate for reduced-cost fixing, and caches objective
// integrality keyed on `(baseModel, objective)` to avoid repeated scans. In exact mode, escalates
// from Neumaier-Shcherbina / Int128 safe bounds to `certifyLpBoundOnly`.
internal class BnbDualBoundCertifier(
    val solveContext: LpSolveContext,
    val numericalMode: Boolean,
    private val sink: SolveStatsSink,
    val objectiveConstant: Long = 0L,
    private val retainCitations: Boolean = false,
    private val useContinuousNonIntegralBound: Boolean = false,
    private val roundExactIntegralBound: Boolean = true,
) {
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
        observer: LpCertificationObserver? = null,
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
        val observer = sink.lp.certificationObserver(route)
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

    fun computeDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        hasObjective: Boolean,
        stop: ExecutionControl,
        route: LpRoute = LpRoute.NODE,
    ): Pair<Double, BigFraction?> {
        if (!hasObjective) return 0.0 to (if (numericalMode) null else BigFraction.ZERO)
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        return if (numericalMode) {
            computeNumericalDualBound(workingModel, res, stop, route) to null
        } else {
            computeExactDualBound(workingModel, res.duals, stop, route)
        }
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
@Suppress("ReturnCount")
internal fun relaxedDualBound(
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
@Suppress("LongParameterList")
internal inline fun interpretFloatNodeLp(
    driver: BnbNodeLpDriver,
    certifier: BnbDualBoundCertifier,
    term: LpFloatTermination?,
    floatRes: FloatLpResult?,
    iters: Int,
    numColumns: Int,
    hasObjective: Boolean,
    objectiveConstant: Double,
    stop: ExecutionControl,
    onInfeasible: (workingModel: LpModel?, iters: Int) -> BnbNodeLpResult,
    fallback: (floatRes: FloatLpResult?, iters: Int) -> BnbNodeLpResult.Optimal,
): BnbNodeLpResult {
    val workingModel = driver.solver.state.ownerWorkingModel()
    return when (term) {
        LpFloatTermination.INFEASIBLE_CANDIDATE -> onInfeasible(workingModel, iters)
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

// Confirms an `INFEASIBLE_CANDIDATE` using numerical Farkas/ray refutation or exact contradiction
// certification, optionally reporting the certificate for conflict clause learning, and discarding
// retained factors when unrefuted.
@Suppress("LongParameterList")
internal inline fun confirmInfeasibleLp(
    driver: BnbNodeLpDriver,
    workingModel: LpModel?,
    numericalMode: Boolean,
    canLearn: Boolean,
    iters: Int,
    sink: SolveStatsSink,
    stop: ExecutionControl,
    onFloatCertificate: (LpModel, FloatFarkasCertificate) -> Unit = { _, _ -> },
    onExactCertificate: (LpModel, CertifiedLpResult) -> Unit = { _, _ -> },
    fallback: () -> BnbNodeLpResult.Optimal,
): BnbNodeLpResult {
    if (numericalMode) {
        val cert = if (workingModel != null && canLearn && !stop()) {
            driver.solver.floatFarkasCertificate(stop)
        } else {
            null
        }
        val refuted = cert != null || (!stop() && driver.floatRayRefutes(stop))
        if (refuted) {
            if (cert != null && workingModel != null) onFloatCertificate(workingModel, cert)
            sink.lp.observeInfeasiblePrune()
            return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
        }
    } else {
        val certified = driver.certifyContradiction(workingModel, stop)
        if (certified != null) {
            if (workingModel != null && canLearn && !stop()) onExactCertificate(workingModel, certified)
            sink.lp.observeInfeasiblePrune()
            return BnbNodeLpResult.Infeasible(exactCertified = true, iterations = iters)
        }
    }
    if (stop()) return cancelledNodeLp(iters)
    driver.forgetLiveBasis()
    driver.solver.discardRetainedBasis()
    return fallback()
}

// Confirms a numerical `INFEASIBLE_CANDIDATE` against an optional pre-classified `NodeInfeasibleCheck`,
// preserving warm-basis reuse on unwidened-refuted slack-open nodes unless the driver discarded it.
@Suppress("LongParameterList")
internal inline fun confirmInfeasibleRay(
    infeasibleCheck: NodeInfeasibleCheck?,
    basisDiscarded: Boolean,
    iters: Int,
    sink: SolveStatsSink,
    stop: ExecutionControl,
    classify: (ExecutionControl) -> NodeInfeasibleCheck,
    fallback: (retainWarmBasis: Boolean) -> BnbNodeLpResult.Optimal,
): BnbNodeLpResult {
    val check = infeasibleCheck ?: classify(stop)
    return when {
        check == NodeInfeasibleCheck.REFUTED -> {
            sink.lp.observeInfeasiblePrune()
            BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
        }
        stop() -> cancelledNodeLp(iters)
        else -> fallback(check == NodeInfeasibleCheck.UNWIDENED_REFUTED && !basisDiscarded)
    }
}

// Solves a node LP in exact mode through `LpScopedSolver.solve`, escalating undecided verdicts to an
// exact dual-bound check on a float solve before falling back to the inherited node bound.
@Suppress("LongParameterList", "ReturnCount")
internal inline fun solveExactNodeLp(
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

internal sealed interface RootLpSettlement {
    data object Infeasible : RootLpSettlement
    class Optimal(val result: BnbNodeLpResult.Optimal) : RootLpSettlement
    data object Unsettled : RootLpSettlement
}

// Settles a depth-0 root LP solve outcome (used on restarts and root reprocessing).
@Suppress("LongParameterList")
internal fun settleRootFloatLp(
    driver: BnbNodeLpDriver,
    certifier: BnbDualBoundCertifier,
    outcome: NodeLpSolveOutcome,
    hasObjective: Boolean,
    objectiveConstant: Double,
    sink: SolveStatsSink,
    stop: ExecutionControl,
): RootLpSettlement {
    val workingModel = driver.solver.state.ownerWorkingModel()
    return when (outcome.termination) {
        LpFloatTermination.INFEASIBLE_CANDIDATE -> {
            val refuted = if (certifier.numericalMode) {
                !stop() && driver.floatRayRefutes(stop)
            } else {
                driver.certifyContradiction(workingModel, stop) != null
            }
            if (refuted) {
                sink.lp.observeInfeasiblePrune()
                RootLpSettlement.Infeasible
            } else {
                RootLpSettlement.Unsettled
            }
        }
        LpFloatTermination.OPTIMAL_CANDIDATE -> {
            val res = outcome.result ?: return RootLpSettlement.Unsettled
            val (rawBound, rawExact) = certifier.computeDualBound(workingModel, res, hasObjective, stop)
            RootLpSettlement.Optimal(
                res.toNodeLp(rawBound, rawExact, outcome.pivots, objective = res.objective + objectiveConstant),
            )
        }
        else -> RootLpSettlement.Unsettled
    }
}

// Resolves exact incumbent/bound endpoints for optimality-gap checks across finite, spatial, and linear adapters.
@Suppress("LongParameterList")
internal inline fun closesExactGap(
    incumbent: Double,
    exactIncumbent: BigFraction?,
    bound: Double,
    exactBound: BigFraction?,
    requireExact: Boolean = false,
    check: (incumbent: BigFraction, bound: BigFraction) -> Boolean,
): Boolean {
    val inc = if (requireExact) exactIncumbent else (exactIncumbent ?: BigFraction.ofDouble(incumbent))
    val bnd = if (requireExact) exactBound else (exactBound ?: BigFraction.ofDouble(bound))
    if (inc == null || bnd == null) return false
    return check(inc, bnd)
}
