package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactLinearCut
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.NumericalLinearCut
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.isTranscendental
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.lowerBoundDouble
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.lp.engine.solveCertificationWork
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.ulp

internal sealed interface SpatialWitnessOutcome {
    data class Accepted(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
    ) : SpatialWitnessOutcome

    data object Rejected : SpatialWitnessOutcome

    // The checker decided every constraint, and the point violates one or improves nothing.
    data object Refuted : SpatialWitnessOutcome
}

internal fun interface SpatialWitnessChecker {
    fun check(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome
}

// Half the Long range, which keeps both sides of a split representable.
private const val MAX_INTEGER_PIVOT = 4611686018427387904.0

// The largest value of the lower child, or null when no Long split leaves both children smaller than [box].
internal fun integerSplit(box: RealBox, pivot: Double): Long? {
    if (abs(pivot) >= MAX_INTEGER_PIVOT) return null
    val below = floor(pivot).toLong()
    return below.takeIf { it.toDouble() < box.upper && (it + 1L).toDouble() > box.lower }
}

internal data class SpatialBnbConfig(
    val numericalMode: Boolean = true,
    val feasibilityTolerance: Double = 1e-6,
    val operatorResidualAbsTol: Double = 0.0,
    val operatorResidualRelTol: Double = 0.0,
    val absoluteGap: Double = 0.0,
    val relativeGap: Double = 0.0,
    val integralityTolerance: Double = lpIntegralityTolerance(
        if (numericalMode) simplexToleranceFor(feasibilityTolerance) else SIMPLEX_FEASIBILITY_TOLERANCE,
    ),
    val satisfactionOnly: Boolean = false,
    // The source has no real variables, so fixing every discrete column leaves one point to check.
    val discreteSource: Boolean = false,
    val maxTangentRoundsPerNode: Int = 3,
    val maxObbtColumnsPerNode: Int = 8,
    val obbtIterationLimit: Int = 250,
    val exactTerms: Int = 8,
    val pointOnlyTranscendentalFbbt: Boolean = false,
    val lazyTranscendentalEstimators: Boolean = false,
) {
    fun minBoxWidth(lo: Double, hi: Double): Double {
        val scale = maxOf(1.0, abs(lo), abs(hi))
        val tolFloor = if (numericalMode) maxOf(feasibilityTolerance * 1e-3, 1e-12) * scale else 0.0
        val ulpFloor = 4.0 * scale.ulp
        return maxOf(tolFloor, ulpFloor)
    }
}

/**
 * Spatial branch-and-bound [BnbNodeAdapter] over a unified [SpatialExpressionGraph].
 *
 * - Runs FBBT ([SpatialPropagator]) and generates fresh linear estimators from
 *   [NonlinearFunctionTable] as scoped [BnbLocalRow]s on every node.
 * - Interleaves real-bound splits with Boolean/integer splits in the shared [BnbEngine] tree
 *   without waiting for finite coordinates to be pinned.
 * - Never branches on purely linear real columns (`!graph.isNonlinearArgument[col]`).
 * - In numerical mode (`config.numericalMode == true`), runs float simplex and
 *   [FloatDeductionCertificate] exclusively with zero exact certification.
 * - In exact mode (`config.numericalMode == false`), reads [NonlinearFunctionTable] through
 *   certified [TranscendentalArithmetic] enclosures and certifies LP bounds/infeasibility exactly.
 */
@Suppress("TooManyFunctions")
internal class SpatialBnbAdapter(
    val graph: SpatialExpressionGraph,
    val driver: BnbNodeLpDriver,
    val config: SpatialBnbConfig,
    private val witnessChecker: SpatialWitnessChecker,
    private val solveContext: LpSolveContext,
    private val sink: SolveStatsSink,
    private val baseRowSources: List<SpatialLinearRow?> = emptyList(),
    private val session: PropagationSession? = null,
    private val rootCpLevel: Int = 0,
    private val exactArithmetic: TranscendentalArithmetic? = null,
    private val checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = null,
    private val extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
    private val onDualBound: ((Double, BigFraction?) -> Unit)? = null,
) : BnbNodeAdapter, AutoCloseable {

    private val cpSyncedPath = ArrayList<BnbNode>()
    private val cpNodeLevels = IntArrayList()
    private val nodeBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val pointPolish by lazy(LazyThreadSafetyMode.NONE) {
        SpatialPointPolish(graph, maxOf(config.feasibilityTolerance, 1e-9))
    }
    private val nodeExactBoxes = Array(graph.numColumns) { graph.columns[it].exactBox() }
    private val hasAnyToleranceSlack: Boolean =
        baseRowSources.any { it != null } ||
            graph.guardedRows.any { it.row.readsSlack } ||
            config.operatorResidualAbsTol > 0.0 ||
            config.operatorResidualRelTol > 0.0
    private val maxFbbtLpBound: Double = run {
        var maxOrig = 1e10
        for (col in graph.columns) {
            if (col.lower.isFinite()) maxOrig = maxOf(maxOrig, abs(col.lower))
            if (col.upper.isFinite()) maxOrig = maxOf(maxOrig, abs(col.upper))
        }
        (maxOrig * 100.0).coerceAtMost(1e100)
    }
    private var nextLocalRowId = driver.solver.state.rows.lastId + 100_000L

    var lastConflictExplanation: SpatialConflictExplanation? = null
        private set
    var spatialSplits: Long = 0L
        private set
    var obbtProbes: Long = 0L
        private set
    var tangentCutsAdded: Long = 0L
        private set
    var initialEstimatorCutsAdded: Long = 0L
        private set
    var fbbtConflicts: Long = 0L
        private set
    var lpQueries: Long = 0L
        private set
    var lpRefutations: Long = 0L
        private set

    override val numColumns: Int get() = graph.numColumns
    override val integralObjective: Boolean = false
    override val numericalMode: Boolean get() = config.numericalMode

    override fun columnKind(column: Int): BnbColumnKind = graph.columns[column].kind

    override fun columnLower(column: Int): Double = nodeBoxes[column].lower

    override fun columnUpper(column: Int): Double = nodeBoxes[column].upper

    override fun isSatisfactionComplete(): Boolean = config.satisfactionOnly

    override fun externalIncumbentCutoff(): Double = externalCutoff()

    override fun externalIncumbentExactCutoff(): BigFraction? = externalExactCutoff()

    override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
        onDualBound?.invoke(bound, exactBound)
    }

    override fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {
        onIncumbent?.invoke(objective, exactObjective, witness)
    }

    @Suppress("ReturnCount")
    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        if (!numericalMode) {
            if (exactIncumbent == null || exactBound == null) return false
            val absGap = BigFraction.ofDouble(config.absoluteGap) ?: BigFraction.ZERO
            val relGap = BigFraction.ofDouble(config.relativeGap) ?: BigFraction.ZERO
            val incMag = if (exactIncumbent.signum() < 0) exactIncumbent.negated() else exactIncumbent
            val relTerm = relGap * incMag
            val gap = if (absGap >= relTerm) absGap else relTerm
            return exactBound >= exactIncumbent - gap
        }
        if (!incumbent.isFinite() || !bound.isFinite()) return false
        val gap = maxOf(config.absoluteGap, config.relativeGap * abs(incumbent))
        return bound >= incumbent - gap
    }

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        // 1. Sync optional CP PropagationSession via LCA.
        val cp = session
        if (cp != null) {
            when (syncCpSession(cp, node, stop)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }

        // 2. Sync LP driver via LCA (restores parent bounds and pops sibling local rows).
        val synced = driver.syncTo(node, stop = stop)
            ?: return BnbPropagationOutcome.Indeterminate(
                if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
            )
        if (!synced) return BnbPropagationOutcome.Infeasible()

        // 3. Populate current node boxes and build premise log from path decisions.
        val premiseLog = SpatialPremiseLog(graph.numColumns, graph)
        loadCurrentBoxes(cp, node, premiseLog)

        // 4. Run FBBT over linear rows, live-activated guarded rows, and unified NonlinearFunctionTable operators.
        val propResult = if (numericalMode) {
            SpatialPropagator.propagateNumerical(
                graph = graph,
                boxes = nodeBoxes,
                premiseLog = premiseLog,
                integralityTol = config.integralityTolerance,
                operatorAbsTol = config.operatorResidualAbsTol,
                operatorRelTol = config.operatorResidualRelTol,
                stop = stop,
            )
        } else {
            val arith = requireNotNull(exactArithmetic) { "exact spatial B&B requires TranscendentalArithmetic" }
            SpatialPropagator.propagateExact(
                graph = graph,
                boxes = nodeExactBoxes,
                arithmetic = arith,
                premiseLog = premiseLog,
                terms = config.exactTerms,
                pointOnlyTranscendentalOps = config.pointOnlyTranscendentalFbbt,
                stop = stop,
            )
        }
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        when (propResult) {
            is SpatialPropagationResult.Conflict -> {
                fbbtConflicts++
                lastConflictExplanation = propResult.explanation
                return BnbPropagationOutcome.Infeasible(propResult.explanation)
            }
            is SpatialPropagationResult.Tightened -> Unit
        }

        if (!numericalMode) {
            for (c in 0 until graph.numColumns) {
                nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
            }
        }

        // Collect all guarded rows active AFTER FBBT (including activators fixed during FBBT).
        val activeGuarded = collectActiveGuardedRows()

        // 5. Push FBBT-tightened discrete bounds back to CP and all tightened bounds to LP before building cuts.
        val extraBounds = collectTightenedBounds(cp)
        if (cp != null && extraBounds.isNotEmpty()) {
            when (applyBoundsToCp(cp, extraBounds)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
        }
        if (extraBounds.isNotEmpty()) {
            when (driver.applyNodeEdits(extraBounds, emptyList(), stop)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(
                    if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                )
            }
        }

        // 6. Build fresh linear estimators from NonlinearFunctionTable over the tightened boxes,
        //    plus any newly active guarded linear rows for this subtree.
        val estimatorRows = buildNodeEstimatorRows(stop) + buildActiveGuardedLocalRows(activeGuarded)
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        if (estimatorRows.isNotEmpty()) {
            when (driver.applyNodeEdits(emptyList(), estimatorRows, stop)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(
                    if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                )
            }
        }

        return BnbPropagationOutcome.Consistent(extraBounds, estimatorRows)
    }

    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult {
        sink.lp.observeNodePass()
        if (!numericalMode) {
            sink.lp.observeSolve()
            return solveExactNodeLp(node, warm, stop)
        }
        val (term, floatRes, totalIters) = driver.solveNodeFloat(node, warm, stop, sink.lp)
        return interpretNumericalLpResult(node, term, floatRes, totalIters, stop)
    }

    private fun interpretNumericalLpResult(
        node: BnbNode,
        term: LpFloatTermination?,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val workingModel = driver.solver.state.ownerWorkingModel()
        return when (term) {
            // Nonlinear envelopes over wide boxes mix magnitudes the simplex tolerances cannot resolve, so only a
            // checked ray that still contradicts the tolerance-relaxed rows closes the node; otherwise it keeps its
            // inherited bound, tests the node box midpoint, and splits.
            LpFloatTermination.INFEASIBLE_CANDIDATE -> when {
                floatRayRefutesWithinTolerance(stop) -> {
                    sink.lp.observeInfeasiblePrune()
                    BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
                }
                stop() -> BnbNodeLpResult.Indeterminate(reason = TerminationReason.Cancelled, iterations = iters)
                else -> fallbackNodeResult(node, null, iters, boxMidpointPrimal())
            }
            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = floatRes ?: return fallbackNodeResult(node, null, iters)
                val certBound = computeNumericalDualBound(workingModel, res)
                BnbNodeLpResult.Optimal(
                    objective = res.objective,
                    certifiedBound = certBound,
                    exactBound = null,
                    primal = res.primal,
                    duals = res.duals,
                    basis = res.basis,
                    iterations = iters,
                )
            }
            LpFloatTermination.UNBOUNDED_CANDIDATE -> {
                val recession = driver.lastFloatRecession
                val primal = recession?.point?.primal ?: floatRes?.primal ?: DoubleArray(numColumns)
                val ray = recession?.direction ?: DoubleArray(numColumns)
                BnbNodeLpResult.Unbounded(primal, ray, iters)
            }
            LpFloatTermination.CANCELLED -> BnbNodeLpResult.Indeterminate(
                reason = TerminationReason.Cancelled,
                iterations = iters,
            )
            else -> if (stop()) {
                BnbNodeLpResult.Indeterminate(reason = TerminationReason.Cancelled, iterations = iters)
            } else {
                fallbackNodeResult(node, floatRes, iters)
            }
        }
    }

    private fun computeNumericalDualBound(workingModel: LpModel?, res: FloatLpResult): Double {
        if (workingModel == null) return Double.NEGATIVE_INFINITY
        val observer = sink.lp.certificationObserver(LpRoute.NODE)
        val cert = FloatDeductionCertificate.of(
            workingModel, res.duals, observer, feasibilityTolerance = solveContext.feasibilityTolerance,
        )
        if (cert != null) {
            val full = if (cert.isIntegralObjective()) cert.roundedLowerBound else cert.continuousLowerBound
            if (full.isFinite()) return full
        }
        return Double.NEGATIVE_INFINITY
    }

    @Suppress("ReturnCount")
    private fun solveExactNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult {
        lpQueries++
        val observer = sink.lp.certificationObserver(LpRoute.NODE)
        val certified = driver.solver.solve(
            warm = warm,
            token = stop,
            observer = observer,
            claim = if (config.satisfactionOnly) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
        )
        val iters = driver.solver.lastMetrics.pivots
        stop.charge(maxOf(1L, iters.toLong()))
        sink.lp.observeEngineCost(LpRoute.NODE, driver.solver.lastMetrics)
        if (certified == null) {
            return if (stop()) {
                BnbNodeLpResult.Indeterminate(reason = TerminationReason.Cancelled, iterations = iters)
            } else {
                fallbackNodeResult(node, null, iters)
            }
        }
        return when (certified.verdict) {
            LpVerdict.INFEASIBLE -> {
                lpRefutations++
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
                val lowerDouble = exactBound?.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY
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
                // Try certified lower bound if float solved cleanly.
                val workingModel = driver.solver.state.ownerWorkingModel()
                val (_, floatRes) = driver.solveCurrentFloat(node, null, stop)
                if (workingModel != null && floatRes != null) {
                    val tight = certifiedTightObjectiveLowerBound(
                        workingModel, floatRes.duals, observer, solveContext.certificationPolicy,
                    )
                    val exactBound: BigFraction? = tight?.let { BigFraction.ofDouble(it) }
                        ?: certifyLpBoundOnly(
                            workingModel,
                            floatRes.duals,
                            solveContext.reconstructionLimits(workingModel, solveCertificationWork(0L, 0L, stop)),
                            stop,
                            observer = observer,
                            policy = solveContext.certificationPolicy,
                        ).bound?.value
                    if (exactBound != null) {
                        return BnbNodeLpResult.Optimal(
                            objective = floatRes.objective,
                            certifiedBound = exactBound.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY,
                            exactBound = exactBound,
                            primal = floatRes.primal,
                            duals = floatRes.duals,
                            basis = floatRes.basis,
                            iterations = iters,
                        )
                    }
                }
                fallbackNodeResult(node, floatRes, iters)
            }
        }
    }

    override fun checkUnbounded(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): Any? = checkUnboundedRay?.invoke(result.primal, result.direction, stop)

    override fun unboundedIncumbent(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (!numericalMode || result.primal.size < graph.numColumns) return null
        val point = roundDiscreteAndRepair(result.primal, stop) ?: return null
        val accepted = tryWitness(point, null, stop) ?: return null
        return BnbIncumbentCheck.Feasible(
            objective = accepted.objective,
            exactObjective = accepted.exactObjective,
            witness = accepted.witness,
            canCloseLeaf = false,
        )
    }

    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        // 1. Branch an unfixed guarded-row activator first so conditional/disjunctive constraints activate
        //    and bound otherwise-unconstrained coordinates before splitting open continuous domains.
        findUnfixedGuardedActivatorBranch(node, result.primal)?.let { return it }

        // 2. Try OBBT on open nonlinear arguments to close unbounded sides.
        val obbtChanges = runObbtOnOpenNonlinearColumns(stop) ?: return buildInfeasibleObbtBranch(0)
        if (obbtChanges.isNotEmpty()) {
            return BnbBranch(
                children = listOf(
                    BnbBranchChild(
                        boundChanges = obbtChanges,
                        adapterState = node.adapterState,
                        preferred = true,
                        dualBoundCap = node.dualBoundCap,
                    ),
                ),
                source = BnbBranchSource.ADAPTER,
            )
        }
        // 3. Otherwise split an open nonlinear argument at a finite pivot (0 or LP coordinate).
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col]) continue
            val box = nodeBoxes[col]
            if (box.isBounded) continue
            val pivot = chooseOpenSplitPoint(box, result.primal.getOrElse(col) { 0.0 }) ?: continue
            if (graph.columns[col].kind == BnbColumnKind.INTEGER) {
                val below = integerSplit(box, pivot) ?: continue
                return BnbBranch(
                    children = splitInteger(node, col, pivot, below, node.dualBound, node.dualBound,
                        preferUpper = false),
                    source = BnbBranchSource.ADAPTER,
                    column = col,
                )
            }
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            return buildRealSplitBranch(node, col, pivot, result.primal.getOrElse(col) { pivot })
        }
        return null
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? {
        if (!numericalMode) return null
        return driver.probeColumnFloat(
            column,
            floorValue,
            result.basis,
            iterationLimit,
            stop,
            refutes = ::floatRayRefutesWithinTolerance,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
        checkFixedDiscretePoint(stop)?.let { return it }
        var currentRes = result
        var currentPrimal = currentRes.primal
        var currentExactPrimal =
            (currentRes.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)?.witness?.primal

        // 0. In exact satisfaction mode, test the initial LP primal point before spending tangent work.
        if (!numericalMode && config.satisfactionOnly &&
            !currentRes.isFallback && currentPrimal.size >= graph.numColumns && currentExactPrimal != null &&
            inspectDiscreteFractionality(currentPrimal).allIntegral
        ) {
            tryWitness(currentPrimal, currentExactPrimal, stop)?.let { accepted ->
                return buildFeasibleOutcome(accepted, currentRes, isExactPoint = true)
            }
        }

        // 1. Try tangent separation rounds at the current LP point when nonlinear ops are violated.
        if (!currentRes.isFallback && currentPrimal.size >= graph.numColumns) {
            repeat(config.maxTangentRoundsPerNode) {
                if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
                val cuts = separateViolatedTangents(currentPrimal, currentExactPrimal, stop)
                if (cuts.isEmpty()) return@repeat
                tangentCutsAdded += cuts.size
                when (driver.applyNodeEdits(emptyList(), cuts, stop)) {
                    false -> return BnbIncumbentCheck.Infeasible
                    null -> return BnbIncumbentCheck.Indeterminate(
                        if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                    )
                    true -> Unit
                }
                when (val refined = solveNodeLp(node, currentRes.basis, stop)) {
                    is BnbNodeLpResult.Infeasible -> return BnbIncumbentCheck.Infeasible
                    is BnbNodeLpResult.Optimal -> {
                        if (refined.isFallback) return@repeat
                        currentRes = refined
                        currentPrimal = refined.primal
                        currentExactPrimal =
                            (refined.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)?.witness?.primal
                    }
                    else -> return@repeat
                }
            }
        }

        // 2. Inspect discrete integrality and check original-source witnesses (primal + repaired).
        val discreteInfo = inspectDiscreteFractionality(currentPrimal)
        if (currentPrimal.size >= graph.numColumns) {
            if (discreteInfo.allIntegral) {
                tryIntegralPrimalCandidates(currentPrimal, currentExactPrimal, currentRes, stop)?.let { return it }
            } else {
                // Even when discrete variables are fractional, try a fast rounded + forward-repaired primal point.
                val rounded = roundDiscreteAndRepair(currentPrimal, stop)
                if (rounded != null) {
                    tryWitness(rounded, null, stop)?.let { accepted ->
                        return BnbIncumbentCheck.Feasible(
                            objective = accepted.objective,
                            exactObjective = accepted.exactObjective,
                            witness = accepted.witness,
                            canCloseLeaf = false,
                        )
                    }
                }
            }
        }

        if (numericalMode && opensPastFiniteValues()) return unresolvedLeaf(node, currentRes)

        // 3. Branch on any unfixed guarded-row activator whose guarded row is currently violated,
        //    so discrete guards (e.g. float_ne selectors) are never starved behind unrelated nonlinear splits.
        if (discreteInfo.allIntegral && hasViolatedUnfixedGuardedRow(currentPrimal)) {
            findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
                return BnbIncumbentCheck.NeedsBranching(it)
            }
        }

        // 4. Evaluate nonlinear operator violations and choose between spatial real split and discrete split.
        val violation = findWorstNonlinearViolation(currentPrimal, stop)
        val hasRealViolation = violation != null && violation.violation > violationTolerance(violation.scale)

        // Spatial branching NEVER waits for finite coordinates to be pinned:
        // when both discrete fractionality and nonlinear real violation exist, interleave them based on
        // normalized violation vs discrete fractionality (and depth parity tie-break).
        val preferSpatialNow = when {
            !hasRealViolation -> false
            discreteInfo.allIntegral -> true
            violation.normalizedViolation > discreteInfo.maxFractionality -> true
            violation.normalizedViolation > 1e-2 && (node.depth and 1) == 1 -> true
            else -> false
        }

        if (preferSpatialNow && violation != null) {
            val splitBranch = buildSpatialBranchForViolation(node, violation, currentPrimal, stop)
            if (splitBranch != null) return BnbIncumbentCheck.NeedsBranching(splitBranch)
            // Violation exists but every operand of the worst op hit the minimum box width floor.
            // If discrete coordinates are still fractional, let the discrete brancher split them first.
            if (!discreteInfo.allIntegral) {
                return BnbIncumbentCheck.NeedsBranching(null)
            }
            // All discrete coordinates are integral and violated nonlinear ops can no longer be split:
            // check if any other violated op still has a splittable nonlinear real argument.
            val altBranch = findAnySplittableNonlinearBranch(node, currentPrimal)
            if (altBranch != null) return BnbIncumbentCheck.NeedsBranching(altBranch)

            // Rule 4: minimum box width or uncloseable open side -> mark unresolved leaf, NEVER silently prune.
            return unresolvedLeaf(node, currentRes)
        }

        if (!discreteInfo.allIntegral) {
            return BnbIncumbentCheck.NeedsBranching(null)
        }

        // Discrete coordinates are integral and no nonlinear op violated beyond tolerance, yet source check failed
        // (for instance a slightly tighter original residual, unfixed guarded-row activator, or strict boundary).
        findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
            return BnbIncumbentCheck.NeedsBranching(it)
        }
        val fallbackSpatial = findAnySplittableNonlinearBranch(node, currentPrimal)
        if (fallbackSpatial != null) {
            return BnbIncumbentCheck.NeedsBranching(fallbackSpatial)
        }
        val fallback = fallbackBranch(node, currentRes, stop)
        if (fallback != null) {
            return BnbIncumbentCheck.NeedsBranching(fallback)
        }
        return unresolvedLeaf(node, currentRes)
    }

    // Relaxation slack and rounding can keep the bound of a single remaining point below its value, or keep a point
    // that a constraint outside the relaxation forbids. The source check settles both.
    private fun checkFixedDiscretePoint(stop: ExecutionControl): BnbIncumbentCheck? {
        if (!config.discreteSource) return null
        val point = DoubleArray(graph.numColumns)
        for (col in 0 until graph.numColumns) {
            val box = nodeBoxes[col]
            if (graph.columns[col].kind == BnbColumnKind.REAL) {
                point[col] = if (box.isBounded) box.midpoint() else 0.0
            } else {
                // Doubles hold every integer up to this magnitude, so a point box names one value.
                if (!box.isPoint || abs(box.lower) > MAX_EXACT_INTEGER_DOUBLE) return null
                point[col] = box.lower
            }
        }
        return when (val outcome = witnessChecker.check(point, null, stop)) {
            is SpatialWitnessOutcome.Accepted -> BnbIncumbentCheck.Feasible(
                objective = outcome.objective,
                exactObjective = outcome.exactObjective,
                witness = outcome.witness,
                canCloseLeaf = true,
            )
            SpatialWitnessOutcome.Refuted -> BnbIncumbentCheck.Infeasible
            SpatialWitnessOutcome.Rejected -> null
        }
    }

    private fun unresolvedLeaf(node: BnbNode, result: BnbNodeLpResult.Optimal) = BnbIncumbentCheck.UnresolvedLeaf(
        bound = maxOf(node.dualBound, result.certifiedBound),
        exactBound = result.exactBound ?: node.exactDualBound,
        reason = TerminationReason.RepresentationDeclined,
    )

    // A coordinate open past the largest finite double leaves that end as its only point, and splitting the others
    // gives it no more. The box can still hold a real solution, so it stays unresolved.
    private fun opensPastFiniteValues(): Boolean = nodeBoxes.any {
        (it.lower >= Double.MAX_VALUE && it.upper == Double.POSITIVE_INFINITY) ||
            (it.upper <= -Double.MAX_VALUE && it.lower == Double.NEGATIVE_INFINITY)
    }

    override fun fallbackBranch(node: BnbNode, result: BnbNodeLpResult.Optimal, stop: ExecutionControl): BnbBranch? {
        // First check unfixed discrete columns.
        for (col in 0 until graph.numColumns) {
            val kind = graph.columns[col].kind
            if (kind == BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (!box.isBounded) {
                val pivot = chooseOpenSplitPoint(box, result.primal.getOrElse(col) { 0.0 }) ?: continue
                val fl = integerSplit(box, pivot) ?: continue
                return BnbBranch(
                    children = createIntegerChildren(
                        node, col, pivot, fl, result, node.dualBound, node.dualBound, false,
                    ),
                    source = BnbBranchSource.FALLBACK,
                    column = col,
                )
            }
            if (box.upper - box.lower >= 1.0 - config.integralityTolerance) {
                val mid = integerSplit(box, box.midpoint()) ?: continue
                return BnbBranch(
                    children = createIntegerChildren(
                        node, col, mid + 0.5, mid, result, node.dualBound, node.dualBound, false,
                    ),
                    source = BnbBranchSource.FALLBACK,
                    column = col,
                )
            }
        }
        // Otherwise split any splittable nonlinear real argument (never purely linear real columns).
        return findAnySplittableNonlinearBranch(node, result.primal)
    }

    override fun createIntegerChildren(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        result: BnbNodeLpResult.Optimal,
        downEstimate: Double,
        upEstimate: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> = splitInteger(node, column, value, floorValue, downEstimate, upEstimate, preferUpper)

    private fun splitInteger(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        downEstimate: Double,
        upEstimate: Double,
        preferUpper: Boolean,
    ): List<BnbBranchChild> {
        val frac = (value - floorValue.toDouble()).coerceIn(0.0, 1.0)
        val down = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = true, ExactLpNumber.of(floorValue))),
            adapterState = node.adapterState,
            preferred = !preferUpper,
            branchColumn = column,
            branchUpper = true,
            branchFraction = frac,
            estimatedBound = downEstimate,
            dualBoundCap = node.dualBoundCap,
        )
        val up = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = false, ExactLpNumber.of(floorValue + 1L))),
            adapterState = node.adapterState,
            preferred = preferUpper,
            branchColumn = column,
            branchUpper = false,
            branchFraction = frac,
            estimatedBound = upEstimate,
            dualBoundCap = node.dualBoundCap,
        )
        return listOf(down, up)
    }

    override fun close() {
        cpSyncedPath.clear()
        cpNodeLevels.clear()
        session?.releaseRetainedState()
        driver.close()
    }

    // -------------------------------------------------------------------------
    // Helpers
    // -------------------------------------------------------------------------

    private fun buildFeasibleOutcome(
        accepted: SpatialWitnessOutcome.Accepted,
        res: BnbNodeLpResult.Optimal,
        isExactPoint: Boolean,
    ): BnbIncumbentCheck.Feasible {
        val canClose = config.satisfactionOnly || (
            isExactPoint && res.exactBound != null && accepted.exactObjective != null &&
                res.exactBound >= accepted.exactObjective
            ) || (
            res.certifiedBound.isFinite() &&
                closesGap(accepted.objective, accepted.exactObjective, res.certifiedBound, res.exactBound)
            )
        return BnbIncumbentCheck.Feasible(
            objective = accepted.objective,
            exactObjective = accepted.exactObjective,
            witness = accepted.witness,
            canCloseLeaf = canClose,
        )
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tryIntegralPrimalCandidates(
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        fun tryPoint(pt: DoubleArray, exact: List<BigFraction>? = null): BnbIncumbentCheck.Feasible? =
            tryWitness(pt, exact, stop)?.let { buildFeasibleOutcome(it, lpResult, isExactPoint = exact != null) }

        fun tryRepaired(base: DoubleArray, withBand: Boolean = true): BnbIncumbentCheck.Feasible? {
            val repaired = graph.repairForwardNumerical(base, stop)
            if (withBand && numericalMode) {
                pullOperatorsIntoResidualBand(base, repaired)?.let { tryPoint(it)?.let { ok -> return ok } }
            }
            return tryPoint(repaired)
        }

        // Prefer a centered point on narrow tolerance-band boxes when it matches the LP objective.
        val centered = buildNarrowBandCenteredPoint(primal)
        if (centered != null && centeredMatchesObjective(centered, primal)) {
            tryPoint(centered)?.let { return it }
        }
        tryPoint(primal, if (numericalMode) null else exactPrimal)?.let { return it }
        val inward = if (numericalMode) clampRealBounds(primal, nominal = false) else null
        val base = inward ?: primal
        if (inward != null) tryPoint(inward)?.let { return it }
        if (centered != null) tryPoint(centered)?.let { return it }
        tryRepaired(base)?.let { return it }
        if (numericalMode) {
            repairInverseNumerical(base, stop)?.let { tryPoint(it)?.let { ok -> return ok } }
            for (slack in doubleArrayOf(0.85, 0.0)) {
                projectOntoRelaxedLinearRows(base, slack)?.let { tryRepaired(it)?.let { ok -> return ok } }
            }
            pointPolish.polish(base, stop)?.let { polished ->
                tryPoint(polished)?.let { return it }
                tryRepaired(polished)?.let { return it }
            }
        }
        nudgeOffStrictBoundaries(base)?.let { nudged ->
            tryPoint(nudged)?.let { return it }
            tryRepaired(nudged, withBand = false)?.let { return it }
        }
        if (numericalMode) {
            clampRealBounds(primal, nominal = true)?.let { nominal ->
                tryPoint(nominal)?.let { return it }
                tryRepaired(nominal, withBand = false)?.let { return it }
                nudgeOffStrictBoundaries(nominal)?.let { nudged ->
                    tryPoint(nudged)?.let { return it }
                    tryRepaired(nudged, withBand = false)?.let { return it }
                }
            }
        }
        extraPrimalProposals?.invoke(primal, stop)?.forEach { proposal ->
            tryPoint(proposal)?.let { return it }
        }
        return null
    }

    private fun tryWitness(
        point: DoubleArray,
        exactPoint: List<BigFraction>?,
        stop: ExecutionControl,
    ): SpatialWitnessOutcome.Accepted? =
        witnessChecker.check(point, exactPoint, stop) as? SpatialWitnessOutcome.Accepted

    private fun nudgeOffStrictBoundaries(primal: DoubleArray): DoubleArray? {
        var changed = false
        val out = primal.copyOf()
        val tol = maxOf(1e-9, config.feasibilityTolerance)
        for (col in 0 until graph.numColumns) {
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (box.isEmpty || box.isPoint) continue
            val v = out[col]
            if (graph.columns[col].strictLower && box.lower.isFinite() && v <= box.lower + tol) {
                out[col] = if (box.upper.isFinite()) box.midpoint() else box.lower + 1.0
                changed = true
            } else if (graph.columns[col].strictUpper && box.upper.isFinite() && v >= box.upper - tol) {
                out[col] = if (box.lower.isFinite()) box.midpoint() else box.upper - 1.0
                changed = true
            }
        }
        fun nudgeStrictRow(row: SpatialLinearRow) {
            if (!row.strictLower && !row.strictUpper) return
            var act = 0.0
            for (k in row.columns.indices) act += row.coefficients[k] * out[row.columns[k]]
            val needUp = row.strictLower && row.lower.isFinite() && act <= row.lower + tol
            val needDown = row.strictUpper && row.upper.isFinite() && act >= row.upper - tol
            if (!needUp && !needDown) return
            for (k in row.columns.indices) {
                val col = row.columns[k]
                if (graph.columns[col].kind != BnbColumnKind.REAL) continue
                val a = row.coefficients[k]
                if (a == 0.0) continue
                val box = nodeBoxes[col]
                if (box.isEmpty || box.isPoint) continue
                val moveUp = (needUp && a > 0.0) || (needDown && a < 0.0)
                val target = if (moveUp) {
                    if (box.upper.isFinite()) 0.5 * (out[col] + box.upper) else out[col] + 1.0
                } else {
                    if (box.lower.isFinite()) 0.5 * (out[col] + box.lower) else out[col] - 1.0
                }
                if (target.isFinite() && target != out[col]) {
                    out[col] = target
                    changed = true
                }
            }
        }
        for (row in graph.linearRows) nudgeStrictRow(row)
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            val p = out.getOrElse(g.activatorColumn) { 0.0 }
            val active = if (g.activeWhenTrue) box.lower >= 0.5 || p >= 0.5 else box.upper <= 0.5 || p < 0.5
            if (active) {
                val beforeChanged = changed
                nudgeStrictRow(g.row)
                // If an unfixed guarded activator's chosen side is stuck on a strict boundary,
                // flip the activator to its complementary side so the paired guarded row can nudge.
                if (changed == beforeChanged && box.lower < 0.5 && box.upper > 0.5 && isStrictRowViolated(g.row, out)) {
                    out[g.activatorColumn] = if (p >= 0.5) 0.0 else 1.0
                    changed = true
                }
            }
        }
        // Second pass for any guarded rows newly activated by an activator flip above.
        if (changed) {
            for (g in graph.guardedRows) {
                val box = nodeBoxes[g.activatorColumn]
                val p = out.getOrElse(g.activatorColumn) { 0.0 }
                val active = if (g.activeWhenTrue) box.lower >= 0.5 || p >= 0.5 else box.upper <= 0.5 || p < 0.5
                if (active) nudgeStrictRow(g.row)
            }
        }
        return if (changed) out else null
    }

    private fun isStrictRowViolated(row: SpatialLinearRow, point: DoubleArray): Boolean {
        if (!row.strictLower && !row.strictUpper) return false
        var act = 0.0
        for (k in row.columns.indices) act += row.coefficients[k] * point[row.columns[k]]
        return (row.strictLower && row.lower.isFinite() && act <= row.lower) ||
            (row.strictUpper && row.upper.isFinite() && act >= row.upper)
    }

    private fun hasViolatedUnfixedGuardedRow(primal: DoubleArray): Boolean {
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            if (box.lower >= 0.5 || box.upper <= 0.5) continue
            val p = primal.getOrElse(g.activatorColumn) { 0.0 }
            val active = if (g.activeWhenTrue) p >= 0.5 else p < 0.5
            if (!active) continue
            var act = 0.0
            for (k in g.row.columns.indices) act += g.row.coefficients[k] * primal[g.row.columns[k]]
            val loViol = g.row.lower.isFinite() && (act < g.row.lower - config.feasibilityTolerance ||
                (g.row.strictLower && act <= g.row.lower))
            val hiViol = g.row.upper.isFinite() && (act > g.row.upper + config.feasibilityTolerance ||
                (g.row.strictUpper && act >= g.row.upper))
            if (loViol || hiViol) return true
        }
        return false
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun projectOntoRelaxedLinearRows(point: DoubleArray, slackFactor: Double): DoubleArray? {
        var copy: DoubleArray? = null
        var anyChanged = false
        for (row in graph.linearRows) {
            if (!row.readsSlack) continue
            val cur = copy ?: point
            var act = 0.0
            var mag = 0.0
            var normSq = 0.0
            for (k in row.columns.indices) {
                val col = row.columns[k]
                val a = row.coefficients[k]
                val v = cur[col]
                if (!v.isFinite()) {
                    normSq = 0.0
                    break
                }
                act += a * v
                mag += abs(a * v)
                if (graph.columns[col].kind == BnbColumnKind.REAL) normSq += a * a
            }
            if (normSq <= 0.0) continue
            val target = when {
                row.upper.isFinite() && !row.strictUpper -> {
                    val slack = maxOf(row.rowAbsTol, row.rowRelTol * maxOf(abs(row.upper), mag))
                    val allowed = row.upper + slackFactor * slack
                    if (act > allowed) allowed else null
                }
                else -> null
            } ?: when {
                row.lower.isFinite() && !row.strictLower -> {
                    val slack = maxOf(row.rowAbsTol, row.rowRelTol * maxOf(abs(row.lower), mag))
                    val allowed = row.lower - slackFactor * slack
                    if (act < allowed) allowed else null
                }
                else -> null
            } ?: continue
            val step = (target - act) / normSq
            val out = copy ?: point.copyOf().also { copy = it }
            for (k in row.columns.indices) {
                val col = row.columns[k]
                if (graph.columns[col].kind != BnbColumnKind.REAL) continue
                val spec = graph.columns[col]
                val lo = maxOf(nodeBoxes[col].lower, spec.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY)
                val hi = minOf(nodeBoxes[col].upper, spec.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY)
                val next = (out[col] + step * row.coefficients[k]).coerceIn(lo, hi)
                if (next != out[col]) {
                    out[col] = next
                    anyChanged = true
                }
            }
        }
        return if (anyChanged) copy else null
    }

    private fun buildNarrowBandCenteredPoint(primal: DoubleArray): DoubleArray? {
        if (!numericalMode) return null
        val bandTol = maxOf(config.feasibilityTolerance * 4.0, 1e-6)
        var changed = false
        val out = primal.copyOf(graph.numColumns)
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[c]
            if (!box.isBounded) continue
            val scale = maxOf(1.0, abs(box.lower), abs(box.upper))
            if (box.width > 0.0 && box.width <= bandTol * scale) {
                val mid = box.midpoint()
                if (mid.isFinite() && mid != out[c]) {
                    out[c] = mid
                    changed = true
                }
            }
        }
        return if (changed) out else null
    }

    private fun centeredMatchesObjective(centered: DoubleArray, primal: DoubleArray): Boolean {
        val obj = graph.objective ?: return true
        val cVal = obj.evaluateNumerical(centered)
        val pVal = obj.evaluateNumerical(primal)
        return cVal.isFinite() && pVal.isFinite() && cVal <= pVal + 1e-12 * maxOf(1.0, abs(pVal))
    }

    private fun roundDiscreteAndRepair(primal: DoubleArray, stop: ExecutionControl): DoubleArray? {
        val rounded = primal.copyOf(graph.numColumns)
        for (c in 0 until graph.numColumns) {
            val spec = graph.columns[c]
            if (spec.kind == BnbColumnKind.REAL) continue
            val v = rounded[c]
            if (!v.isFinite()) return null
            val r = round(v).coerceIn(nodeBoxes[c].lower, nodeBoxes[c].upper)
            if (abs(r - round(r)) > config.integralityTolerance) return null
            rounded[c] = r
        }
        return graph.repairForwardNumerical(rounded, stop)
    }

    private data class DiscreteFractionalInfo(val allIntegral: Boolean, val maxFractionality: Double)

    private fun inspectDiscreteFractionality(primal: DoubleArray): DiscreteFractionalInfo {
        if (primal.size < graph.numColumns) return DiscreteFractionalInfo(false, 0.5)
        var maxFrac = 0.0
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind == BnbColumnKind.REAL) continue
            val v = primal[c]
            if (!v.isFinite()) return DiscreteFractionalInfo(false, 0.5)
            val dist = abs(v - round(v))
            if (dist > maxFrac) maxFrac = dist
        }
        return DiscreteFractionalInfo(maxFrac <= config.integralityTolerance, maxFrac)
    }

    private data class OpViolation(
        val opIndex: Int,
        val violation: Double,
        val scale: Double,
        val normalizedViolation: Double,
    )

    private fun violationTolerance(scale: Double): Double =
        if (numericalMode) maxOf(config.feasibilityTolerance, 1e-9) * maxOf(1.0, scale) else 0.0

    private fun findWorstNonlinearViolation(primal: DoubleArray, stop: ExecutionControl): OpViolation? {
        if (primal.size < graph.numColumns) return null
        var best: OpViolation? = null
        for ((idx, op) in graph.ops.withIndex()) {
            val argBoxes = List(op.arguments.size) { k ->
                val v = primal[op.arguments[k]]
                if (v.isFinite()) RealBox.point(v) else nodeBoxes[op.arguments[k]]
            }
            val img = NonlinearFunctionTable.forwardNumerical(op.operator, argBoxes) { stop.charge(1L) }
            val y = primal[op.result]
            val viol = when {
                !y.isFinite() -> Double.POSITIVE_INFINITY
                img.isEmpty -> Double.POSITIVE_INFINITY
                y < img.lower -> img.lower - y
                y > img.upper -> y - img.upper
                else -> 0.0
            }
            if (viol <= 0.0) continue
            val scale = maxOf(1.0, abs(y), if (img.lower.isFinite()) abs(img.lower) else 0.0)
            val norm = viol / scale
            if (best == null || norm > best.normalizedViolation) {
                best = OpViolation(idx, viol, scale, norm)
            }
        }
        return best
    }

    private fun buildSpatialBranchForViolation(
        node: BnbNode,
        violation: OpViolation,
        primal: DoubleArray,
        stop: ExecutionControl,
    ): BnbBranch? {
        val op = graph.ops[violation.opIndex]
        // Choose the argument of this violated operator with the largest splittable width.
        var bestCol = -1
        var bestScore = -1.0
        for (arg in op.arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[arg]
            if (!box.isBounded) {
                bestCol = arg
                bestScore = Double.POSITIVE_INFINITY
                break
            }
            val w = box.width
            if (w <= config.minBoxWidth(box.lower, box.upper)) continue
            if (w > bestScore) {
                bestScore = w
                bestCol = arg
            }
        }
        if (bestCol < 0) return buildIntegerOperandSplitBranch(node, op, primal)
        val box = nodeBoxes[bestCol]
        if (!box.isBounded) {
            val obbt = probeColumnObbt(bestCol, stop) ?: return buildInfeasibleObbtBranch(bestCol)
            if (obbt.isNotEmpty()) {
                return BnbBranch(
                    children = listOf(
                        BnbBranchChild(
                            boundChanges = obbt,
                            adapterState = node.adapterState,
                            preferred = true,
                            dualBoundCap = node.dualBoundCap,
                        ),
                    ),
                    source = BnbBranchSource.ADAPTER,
                    column = bestCol,
                )
            }
            val pivot = chooseOpenSplitPoint(box, primal.getOrElse(bestCol) { 0.0 }) ?: return null
            return buildRealSplitBranch(node, bestCol, pivot, primal.getOrElse(bestCol) { pivot })
        }
        val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(bestCol) { box.midpoint() }) ?: return null
        return buildRealSplitBranch(node, bestCol, pivot, primal.getOrElse(bestCol) { pivot })
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun buildIntegerOperandSplitBranch(node: BnbNode, op: SpatialOpNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestWidth = -1.0
        for (arg in op.arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.INTEGER) continue
            val b = nodeBoxes[arg]
            if (!b.isBounded) {
                bestCol = arg
                break
            }
            val w = b.upper - b.lower
            if (w >= 1.0 - config.integralityTolerance && w > bestWidth) {
                bestWidth = w
                bestCol = arg
            }
        }
        if (bestCol < 0) return null
        val box = nodeBoxes[bestCol]
        val p = primal.getOrElse(bestCol) { 0.0 }
        val fl = if (!box.isBounded) {
            val raw = chooseOpenSplitPoint(box, p) ?: return null
            floor(raw).toLong()
        } else {
            val lo = ceil(box.lower - config.integralityTolerance).toLong()
            val hi = floor(box.upper + config.integralityTolerance).toLong()
            if (lo >= hi) return null
            val raw = if (p.isFinite() && p >= lo && p < hi) floor(p).toLong() else lo + (hi - lo) / 2L
            raw.coerceIn(lo, hi - 1L)
        }
        val dummy = BnbNodeLpResult.Optimal(
            node.dualBound, node.dualBound, node.exactDualBound, primal, DoubleArray(0), null, 0,
        )
        return BnbBranch(
            children = createIntegerChildren(
                node, bestCol, fl + 0.5, fl, dummy, node.dualBound, node.dualBound, false,
            ),
            source = BnbBranchSource.ADAPTER,
            column = bestCol,
        )
    }

    private fun findAnySplittableNonlinearBranch(
        node: BnbNode,
        primal: DoubleArray,
    ): BnbBranch? {
        var bestCol = -1
        var bestWidth = -1.0
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col]) continue
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (!box.isBounded) {
                val pivot = chooseOpenSplitPoint(box, primal.getOrElse(col) { 0.0 }) ?: continue
                return buildRealSplitBranch(node, col, pivot, primal.getOrElse(col) { pivot })
            }
            val w = box.width
            if (w <= config.minBoxWidth(box.lower, box.upper)) continue
            if (w > bestWidth) {
                bestWidth = w
                bestCol = col
            }
        }
        if (bestCol < 0) return null
        val box = nodeBoxes[bestCol]
        val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(bestCol) { box.midpoint() }) ?: return null
        return buildRealSplitBranch(node, bestCol, pivot, primal.getOrElse(bestCol) { pivot })
    }

    private fun chooseBoundedSplitPoint(box: RealBox, lpPoint: Double): Double? {
        val lo = box.lower
        val hi = box.upper
        val w = hi - lo
        if (!w.isFinite() || w <= config.minBoxWidth(lo, hi)) return null
        val mid = box.midpoint()
        val split = if (lpPoint.isFinite() && lpPoint > lo && lpPoint < hi) {
            val clamped = lpPoint.coerceIn(lo + 0.15 * w, hi - 0.15 * w)
            0.5 * mid + 0.5 * clamped
        } else {
            mid
        }
        val safe = if (split > lo && split < hi) split else mid
        return if (safe > lo && safe < hi) safe else null
    }

    private fun chooseOpenSplitPoint(box: RealBox, lpPoint: Double): Double? {
        val lo = box.lower
        val hi = box.upper
        val loMargin = if (lo.isFinite()) maxOf(1e-3, 1e-3 * abs(lo)) else 0.0
        val hiMargin = if (hi.isFinite()) maxOf(1e-3, 1e-3 * abs(hi)) else 0.0
        val lpInterior = lpPoint.isFinite() &&
            (!lo.isFinite() || lpPoint >= lo + loMargin) &&
            (!hi.isFinite() || lpPoint <= hi - hiMargin)
        val near = lpPoint.coerceIn(-1e6, 1e6)
        val candidate = when {
            lpInterior && near > lo && near < hi -> near
            !lo.isFinite() && !hi.isFinite() -> 0.0
            !lo.isFinite() -> if (hi > 0.0) 0.0 else hi - maxOf(1.0, abs(hi))
            !hi.isFinite() -> if (lo < 0.0) 0.0 else lo + maxOf(1.0, abs(lo))
            else -> box.midpoint()
        }
        return candidate.takeIf { it.isFinite() && it > lo && it < hi }
    }

    private fun buildRealSplitBranch(node: BnbNode, column: Int, pivot: Double, lpValue: Double): BnbBranch? {
        val exactPivot = if (!numericalMode) {
            val exBox = nodeExactBoxes[column]
            val lo = exBox.lower
            val hi = exBox.upper
            if (lo != null && hi != null) {
                val mid = (lo + hi) * BigFraction.ofLong(2L).reciprocal()
                if (mid > lo && mid < hi) mid else BigFraction.ofDouble(pivot)
            } else {
                BigFraction.ofDouble(pivot)
            }
        } else {
            BigFraction.ofDouble(pivot)
        } ?: return null
        val boundNum = ExactLpNumber.of(exactPivot)
        val preferLeft = lpValue <= pivot
        val left = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = true, boundNum)),
            adapterState = node.adapterState,
            preferred = preferLeft,
            branchColumn = -1,
            dualBoundCap = node.dualBoundCap,
        )
        val right = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = false, boundNum)),
            adapterState = node.adapterState,
            preferred = !preferLeft,
            branchColumn = -1,
            dualBoundCap = node.dualBoundCap,
        )
        spatialSplits++
        return BnbBranch(
            children = listOf(left, right),
            source = BnbBranchSource.ADAPTER,
            column = column,
        )
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun buildNodeEstimatorRows(stop: ExecutionControl): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        val rows = ArrayList<BnbLocalRow>()
        if (numericalMode) {
            for (op in graph.ops) {
                if (stop()) break
                val argBoxes = List(op.arguments.size) { nodeBoxes[op.arguments[it]] }
                val cuts = NonlinearFunctionTable.estimatorsNumerical(
                    op = op.operator,
                    args = argBoxes,
                    image = nodeBoxes[op.result],
                    anchor = null,
                ) { stop.charge(1L) }
                for (cut in cuts) {
                    numericalCutToLocalRow(op, cut)?.let(rows::add)
                }
            }
        } else {
            val arith = requireNotNull(exactArithmetic)
            for (op in graph.ops) {
                if (stop()) break
                if (config.lazyTranscendentalEstimators && op.operator.isTranscendental()) {
                    val freeCut = freeExactTranscendentalCut(op.operator)
                    if (freeCut != null) {
                        exactCutToLocalRow(op, freeCut)?.let {
                            rows.add(it)
                            initialEstimatorCutsAdded++
                        }
                    }
                    continue
                }
                val argBoxes = List(op.arguments.size) { nodeExactBoxes[op.arguments[it]] }
                val cuts = try {
                    NonlinearFunctionTable.estimatorsExact(
                        op = op.operator,
                        args = argBoxes,
                        image = nodeExactBoxes[op.result],
                        anchor = null,
                        arithmetic = arith,
                        terms = config.exactTerms,
                    )
                } catch (_: com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit) {
                    continue
                }
                for (cut in cuts) {
                    exactCutToLocalRow(op, cut)?.let {
                        rows.add(it)
                        initialEstimatorCutsAdded++
                    }
                }
            }
        }
        return rows
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun separateViolatedTangents(
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>()
        val tol = if (numericalMode) maxOf(config.feasibilityTolerance * 0.5, 1e-8) else 0.0
        if (numericalMode) {
            for (op in graph.ops) {
                if (stop()) break
                val argBoxes = List(op.arguments.size) { nodeBoxes[op.arguments[it]] }
                val anchor = DoubleArray(op.arguments.size) { primal[op.arguments[it]] }
                val yVal = primal[op.result]
                val cuts = NonlinearFunctionTable.estimatorsNumerical(
                    op = op.operator,
                    args = argBoxes,
                    image = nodeBoxes[op.result],
                    anchor = anchor,
                ) { stop.charge(1L) }
                for (cut in cuts) {
                    val viol = cut.violation(anchor, yVal)
                    if (viol.isFinite() && viol > tol * maxOf(1.0, abs(cut.rhs))) {
                        numericalCutToLocalRow(op, cut)?.let(rows::add)
                    }
                }
            }
        } else {
            val arith = requireNotNull(exactArithmetic)
            val pt = exactPrimal ?: List(graph.numColumns) { BigFraction.ofDouble(primal[it]) ?: BigFraction.ZERO }
            for (op in graph.ops) {
                if (stop()) break
                val argBoxes = List(op.arguments.size) { nodeExactBoxes[op.arguments[it]] }
                if (config.lazyTranscendentalEstimators && op.operator.isTranscendental() &&
                    argBoxes.all { it.isPoint }
                ) {
                    continue
                }
                val rawAnchor = List(op.arguments.size) { pt[op.arguments[it]] }
                val anchor = if (op.operator.isTranscendental()) {
                    List(op.arguments.size) { k -> roundAnchorForExactCut(rawAnchor[k], argBoxes[k], arith) }
                } else {
                    rawAnchor
                }
                val yVal = pt[op.result]
                val cuts = try {
                    NonlinearFunctionTable.estimatorsExact(
                        op = op.operator,
                        args = argBoxes,
                        image = nodeExactBoxes[op.result],
                        anchor = anchor,
                        arithmetic = arith,
                        terms = config.exactTerms,
                    )
                } catch (_: com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit) {
                    continue
                }
                for (cut in cuts) {
                    if (cut.residual(rawAnchor, yVal).signum() > 0) {
                        exactCutToLocalRow(op, cut)?.let(rows::add)
                    }
                }
            }
        }
        return rows
    }

    private fun numericalCutToLocalRow(op: SpatialOpNode, cut: NumericalLinearCut): BnbLocalRow? {
        if (!cut.isFinite()) return null
        val merged = MutableIntObjectMap<BigFraction>(cut.argIndices.size + 1)
        for (k in cut.argIndices.indices) {
            val c = cut.argCoeffs[k]
            if (c == 0.0) continue
            val bf = BigFraction.ofDouble(c) ?: return null
            accumulateCoeff(merged, op.arguments[cut.argIndices[k]], bf)
        }
        if (cut.resultCoeff != 0.0) {
            val bf = BigFraction.ofDouble(cut.resultCoeff) ?: return null
            accumulateCoeff(merged, op.result, bf)
        }
        val rhsBf = BigFraction.ofDouble(cut.rhs) ?: return null
        if (!rhsBf.fitsSpatialLp()) return null
        val terms = sortedLpTerms(merged) ?: return null
        val slack = ExactLpColumn(
            ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), cut.strict)),
            integral = false,
        )
        val row = LpScopedRow(
            nextLocalRowId++, terms, ExactLpNumber.of(rhsBf), slack, ExactLpRow(global = false, strict = cut.strict),
        )
        val delta = cutRelaxationDelta(op, cut)
        val origin: Any? = if (delta == null) {
            Double.POSITIVE_INFINITY
        } else if (delta > 0.0) {
            delta
        } else {
            null
        }
        return BnbLocalRow(row, origin)
    }

    private fun exactCutToLocalRow(op: SpatialOpNode, cut: ExactLinearCut): BnbLocalRow? {
        if (!cut.rhs.fitsSpatialLp()) return null
        val merged = MutableIntObjectMap<BigFraction>(cut.argIndices.size + 1)
        for (k in cut.argIndices.indices) {
            val v = cut.argCoeffs[k]
            if (v.isZero) continue
            if (!v.fitsSpatialLp()) return null
            accumulateCoeff(merged, op.arguments[cut.argIndices[k]], v)
        }
        if (!cut.resultCoeff.isZero) {
            if (!cut.resultCoeff.fitsSpatialLp()) return null
            accumulateCoeff(merged, op.result, cut.resultCoeff)
        }
        val terms = sortedLpTerms(merged) ?: return null
        val slack = ExactLpColumn(
            ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), cut.strict)),
            integral = false,
        )
        val row = LpScopedRow(
            nextLocalRowId++, terms, ExactLpNumber.of(cut.rhs), slack, ExactLpRow(global = false, strict = cut.strict),
        )
        return BnbLocalRow(row)
    }

    private fun accumulateCoeff(merged: MutableIntObjectMap<BigFraction>, col: Int, value: BigFraction) {
        val prev = merged[col]
        val next = if (prev == null) value else prev + value
        if (next.isZero) merged.remove(col) else merged.put(col, next)
    }

    private fun sortedLpTerms(
        merged: MutableIntObjectMap<BigFraction>,
        negate: Boolean = false,
    ): List<Pair<Int, ExactLpNumber>>? {
        if (merged.isEmpty()) return null
        val cols = IntArray(merged.size)
        var idx = 0
        var fits = true
        merged.forEach { col, v ->
            if (!v.fitsSpatialLp()) fits = false
            cols[idx++] = col
        }
        if (!fits) return null
        cols.sort()
        return List(cols.size) { i ->
            val col = cols[i]
            val v = merged.getValue(col)
            col to ExactLpNumber.of(if (negate) v.negated() else v)
        }
    }

    /**
     * Run OBBT on open nonlinear arguments using the live LP solver. Returns `null` if OBBT proves
     * infeasibility, or a list of newly closed bound changes otherwise.
     */
    fun currentExactMidpoint(count: Int): List<BigFraction>? {
        val twoInv = BigFraction.ofLong(2L).reciprocal()
        val out = ArrayList<BigFraction>(count)
        for (c in 0 until count) {
            val box = nodeExactBoxes[c]
            val lo = box.lower ?: return null
            val hi = box.upper ?: return null
            out.add((lo + hi) * twoInv)
        }
        return out
    }

    @Suppress("ReturnCount")
    fun probeExactBound(col: Int, upper: Boolean, stop: ExecutionControl): Pair<Boolean, BigFraction?> {
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val sign = if (upper) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
        val probeObj = ExactLpObjective(List(numVars) { if (it == col) sign else zero }, sense = Sense.MINIMIZE)
        return try {
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            lpQueries++
            val certified = solver.solve(
                warm = null, token = stop, claim = LpClaim.BOUND, completeUnbounded = false,
            )
            stop.charge(maxOf(1L, solver.lastMetrics.pivots.toLong()))
            if (certified?.verdict == LpVerdict.INFEASIBLE) {
                lpRefutations++
                return true to null
            }
            val value = when (certified?.verdict) {
                LpVerdict.ATTAINED_OPTIMUM, LpVerdict.CERTIFIED_BOUND -> certified.bound?.value
                else -> null
            }
            false to if (upper) value?.negated() else value
        } finally {
            solver.replaceObjective(originalObj, ExecutionControl.Never)
            driver.resetSyncTracking()
        }
    }

    private fun runObbtOnOpenNonlinearColumns(stop: ExecutionControl): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>()
        var probed = 0
        for (col in 0 until graph.numColumns) {
            if (probed >= config.maxObbtColumnsPerNode || stop()) break
            if (!graph.isNonlinearArgument[col]) continue
            if (nodeBoxes[col].isBounded) continue
            val colChanges = probeColumnObbt(col, stop) ?: return null
            changes.addAll(colChanges)
            probed++
        }
        return changes
    }

    private fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        if (numericalMode) runFloatObbtOnColumn(col, stop) else runExactObbtOnColumn(col, stop)

    private fun buildInfeasibleObbtBranch(col: Int): BnbBranch {
        val lo = nodeBoxes[col].lower.takeIf { it.isFinite() } ?: 0.0
        val loPlus = ExactLpNumber.of(BigFraction.ofDouble(lo + 1.0) ?: BigFraction.ONE)
        val contradictory = listOf(
            BnbBoundChange(col, upper = false, loPlus),
            BnbBoundChange(col, upper = true, ExactLpNumber.of(BigFraction.ofDouble(lo) ?: BigFraction.ZERO)),
        )
        return BnbBranch(
            children = listOf(BnbBranchChild(boundChanges = contradictory, preferred = true)),
            source = BnbBranchSource.ADAPTER,
            column = col,
        )
    }

    private fun freeExactTranscendentalCut(op: NonlinearOperator): ExactLinearCut? = when (op) {
        NonlinearOperator.Exp ->
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.MINUS_ONE)
        NonlinearOperator.Log ->
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ONE, BigFraction.MINUS_ONE)
        else -> null
    }

    private fun roundAnchorForExactCut(
        value: BigFraction,
        box: ExactBox,
        arithmetic: TranscendentalArithmetic,
    ): BigFraction {
        if (value.maxBitLength() <= 32) return value
        val scale = BigFraction.ofLong(1L shl 32)
        val scaled = arithmetic.multiply(value.negated(), scale)
        val rounded = arithmetic.divide(scaled.ceil().negated(), scale)
        return when {
            box.lower != null && rounded < box.lower -> box.lower
            box.upper != null && rounded > box.upper -> box.upper
            else -> rounded
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun runFloatObbtOnColumn(col: Int, stop: ExecutionControl): List<BnbBoundChange>? {
        val box = nodeBoxes[col]
        val changes = ArrayList<BnbBoundChange>(2)
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val allowance = LpFloatAllowance(work = 0L, iterations = config.obbtIterationLimit)

        fun probeDirection(maximize: Boolean): Pair<Boolean, Double?> {
            obbtProbes++
            val sign = if (maximize) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
            val costs = List(numVars) { if (it == col) sign else zero }
            val probeObj = ExactLpObjective(costs = costs, sense = Sense.MINIMIZE)
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            val attempt = solver.solveFloat(warm = null, token = stop, allowance = allowance)
            val term = solver.lastFloatTermination
            if (term == LpFloatTermination.INFEASIBLE_CANDIDATE) return floatRayRefutesWithinTolerance(stop) to null
            if (term == LpFloatTermination.OPTIMAL_CANDIDATE) {
                val res = attempt?.second
                val wm = solver.state.ownerWorkingModel()
                if (res != null && wm != null) {
                    val cert = FloatDeductionCertificate.of(
                        wm, res.duals, null, feasibilityTolerance = solveContext.feasibilityTolerance,
                    )
                    val bound = cert?.roundedLowerBound
                    if (bound != null && bound.isFinite()) {
                        val widened = if (maximize) {
                            val v = -bound
                            if (abs(v) < 1e-12) 1e-12 else v.nextUp()
                        } else {
                            if (abs(bound) < 1e-12) -1e-12 else bound.nextDown()
                        }
                        return false to widened
                    }
                }
            }
            return false to null
        }

        try {
            if (!box.lower.isFinite()) {
                val (inf, bound) = probeDirection(maximize = false)
                if (inf) return null
                if (bound != null && bound.isFinite()) {
                    BigFraction.ofDouble(bound)?.let {
                        changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(it)))
                    }
                }
            }
            if (!box.upper.isFinite() && !stop()) {
                val (inf, bound) = probeDirection(maximize = true)
                if (inf) return null
                if (bound != null && bound.isFinite()) {
                    BigFraction.ofDouble(bound)?.let {
                        changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(it)))
                    }
                }
            }
        } finally {
            solver.replaceObjective(originalObj, ExecutionControl.Never)
            driver.resetSyncTracking()
        }
        return changes
    }

    @Suppress("ReturnCount")
    private fun runExactObbtOnColumn(col: Int, stop: ExecutionControl): List<BnbBoundChange>? {
        val exactBox = nodeExactBoxes[col]
        val changes = ArrayList<BnbBoundChange>(2)
        if (exactBox.lower == null) {
            obbtProbes++
            val (inf, bound) = probeExactBound(col, upper = false, stop)
            if (inf) return null
            if (bound != null && bound.fitsSpatialLp()) {
                changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(bound)))
            }
        }
        if (exactBox.upper == null && !stop()) {
            obbtProbes++
            val (inf, bound) = probeExactBound(col, upper = true, stop)
            if (inf) return null
            if (bound != null && bound.fitsSpatialLp()) {
                changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(bound)))
            }
        }
        return changes
    }

    private fun collectActiveGuardedRows(): List<SpatialLinearRow> {
        if (graph.guardedRows.isEmpty()) return emptyList()
        val active = ArrayList<SpatialLinearRow>()
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            if (g.activeWhenTrue && box.lower >= 0.5) active.add(g.row)
            else if (!g.activeWhenTrue && box.upper <= 0.5) active.add(g.row)
        }
        return active
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildActiveGuardedLocalRows(rows: List<SpatialLinearRow>): List<BnbLocalRow> {
        if (rows.isEmpty()) return emptyList()
        val result = ArrayList<BnbLocalRow>(rows.size)
        val zero = ExactLpNumber.of(0L)
        val zeroSide = ExactLpSide(zero)
        for (row in rows) {
            val merged = MutableIntObjectMap<BigFraction>(row.columns.size)
            for (k in row.columns.indices) {
                val v = row.exactCoeff(k)
                if (v.isZero) continue
                accumulateCoeff(merged, row.columns[k], v)
            }
            if (merged.isEmpty()) continue
            val lo = row.exactLower
            val hi = row.exactUpper
            if (hi != null && hi.fitsSpatialLp()) {
                val terms = sortedLpTerms(merged) ?: continue
                val slack = if (lo != null && lo == hi) {
                    ExactLpColumn(ExactLpBounds(zeroSide, zeroSide), integral = false)
                } else if (lo != null && !row.strictLower && !row.strictUpper && (hi - lo).fitsSpatialLp()) {
                    ExactLpColumn(
                        ExactLpBounds(zeroSide, ExactLpSide(ExactLpNumber.of(hi - lo))),
                        integral = false,
                    )
                } else {
                    ExactLpColumn(ExactLpBounds(lower = ExactLpSide(zero, row.strictUpper)), integral = false)
                }
                val lpRow = LpScopedRow(
                    nextLocalRowId++,
                    terms,
                    ExactLpNumber.of(hi),
                    slack,
                    ExactLpRow(global = false, strict = row.strictUpper),
                )
                result.add(BnbLocalRow(lpRow, if (row.readsSlack && !row.strictUpper) row else null))
                if (lo != null &&
                    (lo == hi || (!row.strictLower && !row.strictUpper && (hi - lo).fitsSpatialLp()))
                ) {
                    continue
                }
            }
            if (lo != null && lo.fitsSpatialLp()) {
                val negTerms = sortedLpTerms(merged, negate = true) ?: continue
                val slack = ExactLpColumn(
                    ExactLpBounds(lower = ExactLpSide(zero, row.strictLower)),
                    integral = false,
                )
                val lpRow = LpScopedRow(
                    nextLocalRowId++,
                    negTerms,
                    ExactLpNumber.of(lo.negated()),
                    slack,
                    ExactLpRow(global = false, strict = row.strictLower),
                )
                result.add(BnbLocalRow(lpRow, if (row.readsSlack && !row.strictLower) row else null))
            }
        }
        return result
    }

    private fun findUnfixedGuardedActivatorBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        if (graph.guardedRows.isEmpty()) return null
        for (g in graph.guardedRows) {
            val col = g.activatorColumn
            val box = nodeBoxes[col]
            if (box.lower < 0.5 && box.upper > 0.5) {
                val preferTrue = primal.getOrElse(col) { 0.5 } >= 0.5
                val zeroChild = BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L))),
                    adapterState = node.adapterState,
                    preferred = !preferTrue,
                    branchColumn = col,
                    branchUpper = true,
                    branchFraction = 0.5,
                    dualBoundCap = node.dualBoundCap,
                )
                val oneChild = BnbBranchChild(
                    boundChanges = listOf(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L))),
                    adapterState = node.adapterState,
                    preferred = preferTrue,
                    branchColumn = col,
                    branchUpper = false,
                    branchFraction = 0.5,
                    dualBoundCap = node.dualBoundCap,
                )
                return BnbBranch(listOf(zeroChild, oneChild), BnbBranchSource.ADAPTER, col)
            }
        }
        return null
    }

    private fun loadCurrentBoxes(cp: PropagationSession?, node: BnbNode, premiseLog: SpatialPremiseLog) {
        val stateModel = driver.solver.state.model
        for (c in 0 until graph.numColumns) {
            val spec = graph.columns[c]
            val lpBounds = stateModel.column(c).bounds
            val lpLoExact = lpBounds.lower?.number?.value
            val lpHiExact = lpBounds.upper?.number?.value
            var loExact = lpLoExact
            var hiExact = lpHiExact
            if (cp != null) {
                if (spec.kind == BnbColumnKind.BOOLEAN && spec.boolVarId >= 0) {
                    when (cp.boolValue(spec.boolVarId)) {
                        true -> {
                            loExact = BigFraction.ONE
                            hiExact = BigFraction.ONE
                        }
                        false -> {
                            loExact = BigFraction.ZERO
                            hiExact = BigFraction.ZERO
                        }
                        null -> {
                            loExact = if (loExact == null || loExact < BigFraction.ZERO) BigFraction.ZERO else loExact
                            hiExact = if (hiExact == null || hiExact > BigFraction.ONE) BigFraction.ONE else hiExact
                        }
                    }
                } else if (spec.kind == BnbColumnKind.INTEGER && spec.intVarId >= 0) {
                    val dom = cp.intDomain(spec.intVarId)
                    val dLo = BigFraction.ofLong(dom.min)
                    val dHi = BigFraction.ofLong(dom.max)
                    loExact = if (loExact == null || dLo > loExact) dLo else loExact
                    hiExact = if (hiExact == null || dHi < hiExact) dHi else hiExact
                }
            }
            nodeExactBoxes[c] = ExactBox(loExact, hiExact)
            nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
        }
        // Record branch decisions along the path from root in the premise log.
        for (step in node.pathFromRoot()) {
            for (change in step.boundChanges) {
                premiseLog.recordDecision(change.column, change.upper, change.bound)
            }
        }
    }

    private fun collectTightenedBounds(cp: PropagationSession?): List<BnbBoundChange> {
        val stateModel = driver.solver.state.model
        val changes = ArrayList<BnbBoundChange>()
        for (c in 0 until graph.numColumns) {
            val lpBounds = stateModel.column(c).bounds
            val curLo = lpBounds.lower?.number?.value
            val curHi = lpBounds.upper?.number?.value
            var nextLo = if (numericalMode) {
                nodeBoxes[c].lower.takeIf {
                    it.isFinite() && abs(it) <= maxFbbtLpBound
                }?.let { BigFraction.ofDouble(it) }
            } else {
                nodeExactBoxes[c].lower
            }
            var nextHi = if (numericalMode) {
                nodeBoxes[c].upper.takeIf {
                    it.isFinite() && abs(it) <= maxFbbtLpBound
                }?.let { BigFraction.ofDouble(it) }
            } else {
                nodeExactBoxes[c].upper
            }
            if (cp != null) {
                val spec = graph.columns[c]
                if (spec.kind == BnbColumnKind.INTEGER && spec.intVarId >= 0) {
                    val dom = cp.intDomain(spec.intVarId)
                    val dLo = BigFraction.ofLong(dom.min)
                    val dHi = BigFraction.ofLong(dom.max)
                    if (nextLo == null || dLo > nextLo) nextLo = dLo
                    if (nextHi == null || dHi < nextHi) nextHi = dHi
                }
            }
            if (nextLo != null && nextLo.fitsSpatialLp() && (curLo == null || nextLo > curLo)) {
                changes.add(BnbBoundChange(c, upper = false, ExactLpNumber.of(nextLo)))
            }
            if (nextHi != null && nextHi.fitsSpatialLp() && (curHi == null || nextHi < curHi)) {
                changes.add(BnbBoundChange(c, upper = true, ExactLpNumber.of(nextHi)))
            }
        }
        return changes
    }

    // Whether the session holds [node]'s path without a conflict, or null when propagation was interrupted.
    private fun syncCpSession(cp: PropagationSession, node: BnbNode, stop: ExecutionControl): Boolean? {
        val targetPath = node.pathFromRoot()
        var lcaIdx = 0
        val maxCommon = minOf(cpSyncedPath.size, targetPath.size)
        while (lcaIdx < maxCommon && cpSyncedPath[lcaIdx] === targetPath[lcaIdx]) {
            lcaIdx++
        }
        val targetLevel = if (lcaIdx == 0) rootCpLevel else cpNodeLevels[lcaIdx - 1]
        cp.popToLevel(targetLevel)
        while (cpSyncedPath.size > lcaIdx) {
            cpSyncedPath.removeAt(cpSyncedPath.lastIndex)
            cpNodeLevels.removeAtSwap(cpNodeLevels.size - 1)
        }
        for (i in lcaIdx until targetPath.size) {
            if (stop()) return null
            val step = targetPath[i]
            val applied = applyBoundsToCp(cp, step.boundChanges)
            if (applied != true) {
                val revertLevel = if (cpNodeLevels.isEmpty()) rootCpLevel else cpNodeLevels[cpNodeLevels.size - 1]
                cp.popToLevel(revertLevel)
                return applied
            }
            cpSyncedPath.add(step)
            cpNodeLevels.add(cp.decisionLevel)
        }
        return true
    }

    // Whether every change stands without a conflict, or null once an interrupted pin leaves the session partial: its
    // unfinished domain mutation admits no further pin.
    private fun applyBoundsToCp(cp: PropagationSession, changes: List<BnbBoundChange>): Boolean? {
        for (change in changes) {
            val spec = graph.columns[change.column]
            val boundVal = change.bound.value
            val res = when (spec.kind) {
                BnbColumnKind.REAL -> continue
                BnbColumnKind.BOOLEAN -> {
                    if (spec.boolVarId < 0) continue
                    val desired = if (change.upper) {
                        when {
                            boundVal < BigFraction.ZERO || (change.strict && boundVal == BigFraction.ZERO) ->
                                return false
                            boundVal < BigFraction.ONE || (change.strict && boundVal == BigFraction.ONE) -> false
                            else -> continue
                        }
                    } else {
                        when {
                            boundVal > BigFraction.ONE || (change.strict && boundVal == BigFraction.ONE) -> return false
                            boundVal > BigFraction.ZERO || (change.strict && boundVal == BigFraction.ZERO) -> true
                            else -> continue
                        }
                    }
                    val cur = cp.boolValue(spec.boolVarId)
                    if (cur != null) {
                        if (cur == desired) PropagationResult.Implied.EMPTY else PropagationResult.Unsat()
                    } else {
                        cp.pinBool(spec.boolVarId, desired)
                    }
                }
                BnbColumnKind.INTEGER -> {
                    if (spec.intVarId < 0) continue
                    val dom = cp.intDomain(spec.intVarId)
                    if (change.upper) {
                        val fl = boundVal.floorLongOrNull()
                        val isExactInt = boundVal.isInteger
                        val hi = when {
                            fl != null -> if (change.strict && isExactInt) {
                                if (fl == Long.MIN_VALUE) return false else fl - 1L
                            } else fl
                            boundVal.signum() < 0 -> return false
                            else -> dom.max
                        }
                        when {
                            hi < dom.min -> PropagationResult.Unsat()
                            hi >= dom.max -> PropagationResult.Implied.EMPTY
                            else -> cp.pinIntAtMost(spec.intVarId, hi)
                        }
                    } else {
                        val ce = boundVal.ceilLongOrNull()
                        val isExactInt = boundVal.isInteger
                        val lo = when {
                            ce != null -> if (change.strict && isExactInt) {
                                if (ce == Long.MAX_VALUE) return false else ce + 1L
                            } else ce
                            boundVal.signum() > 0 -> return false
                            else -> dom.min
                        }
                        when {
                            lo > dom.max -> PropagationResult.Unsat()
                            lo <= dom.min -> PropagationResult.Implied.EMPTY
                            else -> cp.pinIntAtLeast(spec.intVarId, lo)
                        }
                    }
                }
            }
            if (res is PropagationResult.Unsat) return false
            if (cp.fixpointCancelled) return null
        }
        return true
    }

    private fun floatRayRefutesWithinTolerance(stop: ExecutionControl): Boolean {
        if (!hasAnyToleranceSlack) return driver.solver.floatRayRefutes(stop)
        val rows = driver.solver.state.rows
        val rowSlack = DoubleArray(rows.size) { i ->
            val id = rows.row(i).id
            if (id in 0L until baseRowSources.size.toLong()) {
                baseRowSources[id.toInt()]?.rowSlackInBox(nodeBoxes) ?: 0.0
            } else {
                when (val origin = driver.localRowOrigin(id)) {
                    is SpatialLinearRow -> origin.rowSlackInBox(nodeBoxes)
                    is Double -> origin
                    else -> 0.0
                }
            }
        }
        return driver.solver.floatRayRefutes(stop, rowSlack)
    }

    private fun boxMidpointPrimal(): DoubleArray = DoubleArray(graph.numColumns) { col ->
        val box = nodeBoxes[col]
        when {
            box.isBounded -> box.midpoint()
            box.lower.isFinite() -> box.lower
            box.upper.isFinite() -> box.upper
            else -> 0.0
        }
    }

    // Without an LP bound the propagated ranges still bound the objective. A box far beyond the incumbent would
    // otherwise keep its parent's bound and be split ahead of the boxes that can improve on it.
    private fun fallbackNodeResult(
        node: BnbNode,
        floatRes: FloatLpResult?,
        iters: Int,
        fallbackPrimal: DoubleArray? = null,
    ): BnbNodeLpResult.Optimal {
        val bound = if (numericalMode) maxOf(node.dualBound, graph.objectiveLowerBound(nodeBoxes)) else node.dualBound
        return BnbNodeLpResult.Optimal(
            objective = bound,
            certifiedBound = bound,
            exactBound = node.exactDualBound,
            primal = floatRes?.primal ?: fallbackPrimal ?: DoubleArray(0),
            duals = DoubleArray(0),
            basis = null,
            iterations = iters,
            isFallback = true,
        )
    }

    private fun exactBoxToRealBox(box: ExactBox): RealBox {
        if (box.isEmpty) return RealBox.EMPTY
        val lo = box.lower?.let { q ->
            val d = q.toDouble()
            if (!d.isFinite()) Double.NEGATIVE_INFINITY
            else {
                val exactD = BigFraction.ofDouble(d)
                if (exactD != null && exactD > q) d.nextDown() else d
            }
        } ?: Double.NEGATIVE_INFINITY
        val hi = box.upper?.let { q ->
            val d = q.toDouble()
            if (!d.isFinite()) Double.POSITIVE_INFINITY
            else {
                val exactD = BigFraction.ofDouble(d)
                if (exactD != null && exactD < q) d.nextUp() else d
            }
        } ?: Double.POSITIVE_INFINITY
        return RealBox(lo, hi)
    }

    private fun clampRealBounds(point: DoubleArray, nominal: Boolean): DoubleArray? {
        var copy: DoubleArray? = null
        val limit = minOf(point.size, graph.numColumns)
        for (c in 0 until limit) {
            val col = graph.columns[c]
            if (col.kind != BnbColumnKind.REAL) continue
            val v = point[c]
            if (!v.isFinite()) continue
            val lo = if (nominal) col.nominalLower
            else (col.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY)
            val hi = if (nominal) col.nominalUpper
            else (col.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY)
            val clamped = v.coerceIn(lo, hi)
            if (clamped != v) {
                if (copy == null) copy = point.copyOf()
                copy[c] = clamped
            }
        }
        return copy
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun repairInverseNumerical(point: DoubleArray, stop: ExecutionControl): DoubleArray? {
        if (graph.ops.isEmpty() || point.size < graph.numColumns) return null
        var copy: DoubleArray? = null
        val cur = point.copyOf(graph.numColumns)
        for (op in graph.ops) {
            if (stop()) break
            val y = cur[op.result]
            if (!y.isFinite()) continue
            val argPoints = List(op.arguments.size) { k ->
                val v = cur[op.arguments[k]]
                if (v.isFinite()) RealBox.point(v) else nodeBoxes[op.arguments[k]]
            }
            val fwd = NonlinearFunctionTable.forwardNumerical(op.operator, argPoints) { stop.charge(1L) }
            val viol = when {
                fwd.isEmpty -> Double.POSITIVE_INFINITY
                y < fwd.lower -> fwd.lower - y
                y > fwd.upper -> y - fwd.upper
                else -> 0.0
            }
            if (viol <= 0.0) continue
            val targetImg = RealBox.point(y)
            for (k in op.arguments.indices) {
                val argCol = op.arguments[k]
                if (graph.columns[argCol].kind != BnbColumnKind.REAL) continue
                val box = nodeBoxes[argCol]
                if (box.isPoint) continue
                val probeArgs = List(op.arguments.size) { j ->
                    if (j == k) box else argPoints[j]
                }
                val bwd = NonlinearFunctionTable.backwardNumerical(op.operator, probeArgs, targetImg) {
                    stop.charge(1L)
                } ?: continue
                val candBox = bwd[k].intersect(box)
                if (candBox.isEmpty) continue
                val v = cur[argCol]
                val next = when {
                    candBox.isBounded -> if (v.isFinite()) {
                        v.coerceIn(candBox.lower, candBox.upper)
                    } else {
                        candBox.midpoint()
                    }
                    candBox.lower.isFinite() -> maxOf(candBox.lower, if (v.isFinite()) v else candBox.lower)
                    candBox.upper.isFinite() -> minOf(candBox.upper, if (v.isFinite()) v else candBox.upper)
                    else -> continue
                }
                if (next.isFinite() && next != v) {
                    cur[argCol] = next
                    if (copy == null) copy = cur
                    break
                }
            }
        }
        return copy
    }

    private fun pullOperatorsIntoResidualBand(point: DoubleArray, repaired: DoubleArray): DoubleArray? {
        if (config.operatorResidualAbsTol <= 0.0 && config.operatorResidualRelTol <= 0.0) return null
        var copy: DoubleArray? = null
        for (op in graph.ops) {
            val resCol = op.result
            if (resCol >= point.size || resCol >= repaired.size) continue
            val v = point[resCol]
            val f = repaired[resCol]
            if (!v.isFinite() || !f.isFinite()) continue
            val tol = maxOf(config.operatorResidualAbsTol, config.operatorResidualRelTol * (abs(v) + abs(f)))
            val safeTol = tol * 0.95
            val diff = v - f
            if (abs(diff) > safeTol) {
                val pulled = f + if (diff > 0.0) safeTol else -safeTol
                val col = graph.columns[resCol]
                val lo = col.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY
                val hi = col.exactUpper?.toInwardUpperDouble() ?: Double.POSITIVE_INFINITY
                val bounded = pulled.coerceIn(lo, hi)
                if (bounded != v) {
                    if (copy == null) copy = point.copyOf()
                    copy[resCol] = bounded
                }
            }
        }
        return copy
    }

    private fun cutRelaxationDelta(op: SpatialOpNode, cut: NumericalLinearCut): Double? {
        if (cut.resultCoeff == 0.0 ||
            (config.operatorResidualAbsTol <= 0.0 && config.operatorResidualRelTol <= 0.0)
        ) {
            return 0.0
        }
        if (config.operatorResidualRelTol >= 1.0) return null
        val yBox = nodeBoxes[op.result]
        if (config.operatorResidualRelTol > 0.0 && !yBox.isBounded) return null
        val yMag = if (yBox.isBounded) maxOf(abs(yBox.lower), abs(yBox.upper)) else 0.0
        val effRel = if (config.operatorResidualRelTol > 0.0) {
            ((2.0 * config.operatorResidualRelTol) / (1.0 - config.operatorResidualRelTol)).nextUp()
        } else {
            0.0
        }
        val slack = maxOf(config.operatorResidualAbsTol, (effRel * yMag).nextUp())
        val delta = (abs(cut.resultCoeff) * slack).nextUp()
        return delta.takeIf { it.isFinite() }
    }

    private fun BigFraction.fitsSpatialLp(): Boolean = maxBitLength() <= SPATIAL_MAX_LP_BITS

    companion object {
        @Suppress("LongParameterList")
        fun open(
            graph: SpatialExpressionGraph,
            config: SpatialBnbConfig,
            witnessChecker: SpatialWitnessChecker,
            solveContext: LpSolveContext = if (config.numericalMode) {
                LpSolveContext.finite(true, simplexToleranceFor(config.feasibilityTolerance))
            } else {
                LpSolveContext.Production
            },
            sink: SolveStatsSink = SolveStatsSink("spatial-bnb", LpRoute.NODE),
            session: PropagationSession? = null,
            rootCpLevel: Int = 0,
            exactArithmetic: TranscendentalArithmetic? = null,
            checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = null,
            extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
            externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
            externalExactCutoff: () -> BigFraction? = { null },
            onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
            onDualBound: ((Double, BigFraction?) -> Unit)? = null,
            stop: ExecutionControl = ExecutionControl.Never,
        ): SpatialBnbAdapter? {
            val base = graph.buildBaseLpModelWithRows() ?: return null
            val solver = LpScopedSolver(
                initial = LpExactState(base.model),
                cancellation = stop,
                context = solveContext,
                pricing = LpPricingOptions(),
            )
            val driver = BnbNodeLpDriver(solver)
            return SpatialBnbAdapter(
                graph = graph,
                driver = driver,
                config = config,
                witnessChecker = witnessChecker,
                solveContext = solveContext,
                sink = sink,
                baseRowSources = base.rowSources,
                session = session,
                rootCpLevel = rootCpLevel,
                exactArithmetic = exactArithmetic,
                checkUnboundedRay = checkUnboundedRay,
                extraPrimalProposals = extraPrimalProposals,
                externalCutoff = externalCutoff,
                externalExactCutoff = externalExactCutoff,
                onIncumbent = onIncumbent,
                onDualBound = onDualBound,
            )
        }
    }
}
