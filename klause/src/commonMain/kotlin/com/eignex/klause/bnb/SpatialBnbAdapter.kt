package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactLinearCut
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NonlinearOperator
import com.eignex.klause.arithmetic.nonlinear.NumericalLinearCut
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.nonlinear.isTranscendental
import com.eignex.klause.arithmetic.nonlinear.outwardAddLower
import com.eignex.klause.arithmetic.nonlinear.outwardAddUpper
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.perRoundCutWorkLimit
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
import com.eignex.klause.lp.engine.LpEngineTuning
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
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.includingStop
import com.eignex.util.arrays.argsortBy
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextDown
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sqrt
import kotlin.math.ulp

internal sealed interface SpatialWitnessOutcome {
    data class Accepted(
        val objective: Double,
        val exactObjective: BigFraction?,
        val witness: Any,
    ) : SpatialWitnessOutcome {
        fun feasible(canCloseLeaf: Boolean) =
            BnbIncumbentCheck.Feasible(objective, exactObjective, witness, canCloseLeaf)
    }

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
private val EXACT_HALF = BigFraction.ofLong(2L).reciprocal()

// The largest value of the lower child, or null when no Long split leaves both children smaller than [box].
internal fun integerSplit(box: RealBox, pivot: Double): Long? {
    if (!pivot.isFinite() || abs(pivot) >= MAX_INTEGER_PIVOT) return null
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
    val optimalityTolerance: OptimalityTolerance? = null,
    val integralityTolerance: Double = lpIntegralityTolerance(
        if (numericalMode) simplexToleranceFor(feasibilityTolerance) else SIMPLEX_FEASIBILITY_TOLERANCE,
    ),
    val satisfactionOnly: Boolean = false,
    // The source has no real variables, so fixing every discrete column leaves one point to check.
    val discreteSource: Boolean = false,
    // Per-node spatial caps: exceeding maxTangentRoundsPerNode stops tangent separation and continues to primal
    // checking and branching; exceeding maxObbtColumnsPerNode stops OBBT probing on open nonlinear columns and
    // falls back to open-box splits; exceeding obbtIterationLimit leaves that OBBT direction open; exactTerms
    // sets the Taylor truncation order for exact transcendental enclosures (producing wider sound enclosures).
    val maxTangentRoundsPerNode: Int = 3,
    val maxObbtColumnsPerNode: Int = 8,
    val obbtIterationLimit: Int = 250,
    val exactTerms: Int = 8,
    val pointOnlyTranscendentalFbbt: Boolean = false,
    val lazyTranscendentalEstimators: Boolean = false,
    val tuning: BnbTuning = BnbTuning.DEFAULT,
    val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val cutTuning: CutTuning = CutTuning.DEFAULT,
) {
    fun minBoxWidth(lo: Double, hi: Double): Double {
        if (!numericalMode) return 0.0
        val scale = maxOf(1.0, abs(lo), abs(hi))
        val tolFloor = spatialMinBoxWidthTolerance(feasibilityTolerance) * scale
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
    rootCpLevel: Int = 0,
    private val exactArithmetic: TranscendentalArithmetic? = null,
    private val checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = null,
    private val extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
    private val onDualBound: ((Double, BigFraction?) -> Unit)? = null,
) : BnbNodeAdapter, AutoCloseable {

    private val cpTrail = session?.let { cp ->
        BnbCpTrail(cp, rootCpLevel) { step -> applyBoundsToCp(cp, step.boundChanges) }
    }
    private val nodeBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val rootBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val hasDiscreteColumns: Boolean = graph.columns.any { it.kind != BnbColumnKind.REAL }
    private val singleObjColumn: Int = run {
        val obj = graph.objective ?: return@run -1
        var col = -1
        var count = 0
        for (c in obj.coefficients.indices) {
            if (obj.coefficients[c] != 0.0 || obj.exactCoefficients?.get(c)?.isZero == false) {
                col = c
                count++
            }
        }
        if (count == 1 && col >= 0 && graph.columns[col].kind == BnbColumnKind.REAL) col else -1
    }
    private val singleObjPositive: Boolean =
        singleObjColumn >= 0 && (graph.objective?.coefficients?.get(singleObjColumn) ?: 0.0) > 0.0
    private val rcFixingTolerance = reducedCostFixingTolerance(solveContext.feasibilityTolerance)
    private val rcFixingSafety = reducedCostFixingSafety(solveContext.feasibilityTolerance)
    private var pseudocosts: PseudocostStore? = null
    private var bestLocalIncumbentObjective: Double = Double.POSITIVE_INFINITY
    private var dependedOnExternalCutoff: Boolean = false
    private var emittedRootEstimators: Boolean = false
    private val syncedBoxes = Array(graph.numColumns) { RealBox.ENTIRE }
    private val syncedExactBoxes = Array(graph.numColumns) { ExactBox.ENTIRE }
    private val boxUndoDepths = IntArrayList()
    private val boxUndoCols = IntArrayList()
    private val boxUndoPrevBoxes = ArrayList<RealBox>()
    private val exactBoxUndoDepths = IntArrayList()
    private val exactBoxUndoCols = IntArrayList()
    private val exactBoxUndoPrevBoxes = ArrayList<ExactBox>()
    private val emittedGuardedFlags = BooleanArray(graph.guardedRows.size)
    private val emittedGuardedList = IntArrayList()
    private val emittedGuardedDepths = IntArrayList()
    private val opRefreshScratch = BooleanArray(graph.ops.size)
    private val maxLpBits = config.tuning.spatialMaxLpBits
    private val exactCutAnchorMaxBits = config.tuning.spatialExactCutAnchorMaxBits
    private val exactRoundingBits = config.tuning.spatialExactRoundingBits
    private val pointPolish by lazy(LazyThreadSafetyMode.NONE) {
        SpatialPointPolish(graph, spatialStrictBoundaryMargin(config.feasibilityTolerance), config.tuning)
    }
    private val nodeExactBoxes = Array(graph.numColumns) { graph.columns[it].exactBox() }
    private val hasAnyToleranceSlack: Boolean =
        baseRowSources.any { it != null } ||
            graph.guardedRows.any { it.row.readsSlack } ||
            ((config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0) &&
                graph.ops.any { it.readsSlack })
    private val hasOperatorResidualSlack: Boolean =
        config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0
    private val quadraticCuts by lazy(LazyThreadSafetyMode.NONE) {
        SpatialQuadraticCuts.build(graph, hasOperatorResidualSlack)
    }
    private val productOpCount: Int = graph.ops.count { it.operator == NonlinearOperator.Product }
    private val useLazyMcCormick: Boolean =
        numericalMode && productOpCount > config.tuning.spatialLazyMcCormickThreshold
    private val operatorMonotonicity: Array<EstimatorNeed> by lazy(LazyThreadSafetyMode.NONE) {
        if (numericalMode) {
            computeOperatorMonotonicity(graph, quadraticCuts.protectedProductColumns)
        } else {
            Array(graph.ops.size) { EstimatorNeed.BOTH }
        }
    }
    private val rootBqpSeen = HashSet<String>()
    private val rootRltSeen = HashSet<String>()
    private val maxFbbtLpBound: Double = run {
        var maxOrig = SPATIAL_FBBT_LP_BOUND_BASE
        for (col in graph.columns) {
            if (col.lower.isFinite()) maxOrig = maxOf(maxOrig, abs(col.lower))
            if (col.upper.isFinite()) maxOrig = maxOf(maxOrig, abs(col.upper))
        }
        (maxOrig * SPATIAL_FBBT_LP_BOUND_SCALE).coerceAtMost(SPATIAL_FBBT_LP_BOUND_CAP)
    }
    private var nextLocalRowId = driver.solver.state.rows.lastId + 100_000L
    private var yieldedNodeLp: BnbNode? = null
    private var lastPauseCallback: (() -> Boolean)? = null
    private var preCutWitness: BnbIncumbentCheck.Feasible? = null
    private var syncedDualBoundCap: Double = Double.POSITIVE_INFINITY
    private val capUndoDepths = IntArrayList()
    private val capUndoPrevCaps = ArrayList<Double>()
    private var fractionalPrimalChecks = 0L
    private var integralMultistartChecks = 0L

    var lastConflictColumn: Int? = null
        private set
    var spatialSplits: Long = 0L
        private set
    var tangentCutsAdded: Long = 0L
        private set
    private var globalTangentsAdded: Long = 0L
    private val opGlobalTangentsAdded = IntArray(graph.ops.size)
    private val opGlobalTangentAnchors = Array<ArrayList<Double>?>(graph.ops.size) { null }
    var quadraticCutsAdded: Long = 0L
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
        if (objective.isFinite() && objective < bestLocalIncumbentObjective) {
            bestLocalIncumbentObjective = objective
        }
        onIncumbent?.invoke(objective, exactObjective, witness)
    }

    override fun mayDependOnExternalCutoff(): Boolean = dependedOnExternalCutoff

    override fun attachPseudocosts(store: PseudocostStore) {
        pseudocosts = store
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
            val tol = config.optimalityTolerance
            if (tol != null) return tol.closesGap(exactIncumbent, exactBound)
            return closesExactGap(exactIncumbent, exactBound)
        }
        val inc = exactIncumbent ?: BigFraction.ofDouble(incumbent) ?: return false
        val bnd = exactBound ?: BigFraction.ofDouble(bound) ?: return false
        val tol = config.optimalityTolerance
        if (tol != null) return tol.closesGap(inc, bnd)
        if (!incumbent.isFinite() || !bound.isFinite()) return false
        return closesExactGap(inc, bnd)
    }

    private fun closesExactGap(incumbent: BigFraction, bound: BigFraction): Boolean {
        if (bound >= incumbent) return true
        val absGap = BigFraction.ofDouble(config.absoluteGap) ?: BigFraction.ZERO
        val relGap = BigFraction.ofDouble(config.relativeGap) ?: BigFraction.ZERO
        if (absGap.isZero && relGap.isZero) return false
        val incMag = if (incumbent.signum() < 0) incumbent.negated() else incumbent
        val relTerm = relGap * incMag
        val gap = if (absGap >= relTerm) absGap else relTerm
        return bound >= incumbent - gap
    }

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (numericalMode && driver.hasPendingFloat(node) &&
            (cpTrail == null || cpTrail.path.lastOrNull() === node)
        ) {
            return BnbPropagationOutcome.Consistent(dualBoundCap = minOf(node.dualBoundCap, syncedDualBoundCap))
        }
        yieldedNodeLp = null
        lastPauseCallback = null
        preCutWitness = null

        // 1. Sync optional CP PropagationSession via LCA.
        val cp = session
        if (cpTrail != null) {
            when (cpTrail.syncTo(node, stop)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }

        // 2. Sync LP driver via LCA (restores parent bounds and pops sibling local rows).
        val syncOk = driver.syncTo(node, stop = stop)
        val lcaDepth = (driver.lastSharedNodes - 1).coerceAtLeast(0)
        popSyncedStateAbove(lcaDepth)
        syncOk.lpRejection(stop)?.let { return it }

        // 3. Populate current node boxes.
        loadCurrentBoxes(cp)

        // 4. Run FBBT over linear rows, live-activated guarded rows, optional incumbent cutoff (non-root),
        //    and unified NonlinearFunctionTable operators.
        var syncDualBoundCap = minOf(node.dualBoundCap, syncedDualBoundCap)
        val extCut = if (numericalMode && !config.satisfactionOnly && node.depth > 0) {
            externalCutoff()
        } else {
            Double.POSITIVE_INFINITY
        }
        val effectiveCutoff = if (numericalMode && !config.satisfactionOnly && node.depth > 0) {
            minOf(bestLocalIncumbentObjective, extCut)
        } else {
            Double.POSITIVE_INFINITY
        }
        val preCutoffObjBox = if (singleObjColumn >= 0 && effectiveCutoff.isFinite()) {
            nodeBoxes[singleObjColumn]
        } else {
            null
        }
        val propResult = if (numericalMode) {
            SpatialPropagator.propagateNumerical(
                graph = graph,
                boxes = nodeBoxes,
                integralityTol = config.integralityTolerance,
                operatorAbsTol = config.operatorResidualAbsTol,
                operatorRelTol = config.operatorResidualRelTol,
                objectiveCutoff = effectiveCutoff,
                cutoffMargin = if (effectiveCutoff.isFinite()) {
                    spatialCutoffFbbtMargin(effectiveCutoff, config.feasibilityTolerance)
                } else {
                    0.0
                },
                stop = stop,
                tuning = config.tuning,
            )
        } else {
            val arith = requireNotNull(exactArithmetic) { "exact spatial B&B requires TranscendentalArithmetic" }
            SpatialPropagator.propagateExact(
                graph = graph,
                boxes = nodeExactBoxes,
                arithmetic = arith,
                terms = config.exactTerms,
                pointOnlyTranscendentalOps = config.pointOnlyTranscendentalFbbt,
                stop = stop,
                tuning = config.tuning,
            )
        }
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        when (propResult) {
            is SpatialPropagationResult.Conflict -> {
                fbbtConflicts++
                lastConflictColumn = propResult.column
                if (propResult.usedCutoff && extCut < bestLocalIncumbentObjective) {
                    dependedOnExternalCutoff = true
                }
                return BnbPropagationOutcome.Infeasible()
            }
            is SpatialPropagationResult.Tightened -> {
                if (propResult.usedCutoff && effectiveCutoff.isFinite() &&
                    !restoreCutoffObjectiveBound(preCutoffObjBox, propResult.changedColumns)
                ) {
                    syncDualBoundCap = minOf(syncDualBoundCap, effectiveCutoff)
                    if (extCut < bestLocalIncumbentObjective) {
                        dependedOnExternalCutoff = true
                    }
                }
            }
        }

        if (!numericalMode) {
            for (c in 0 until graph.numColumns) {
                nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
            }
        }

        // Collect only guarded rows newly activated on this path AFTER FBBT.
        val newlyActiveGuardedIndices = collectNewlyActiveGuardedIndices()
        val newlyActiveGuarded = if (newlyActiveGuardedIndices.isEmpty()) {
            emptyList()
        } else {
            List(newlyActiveGuardedIndices.size) { graph.guardedRows[newlyActiveGuardedIndices[it]].row }
        }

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
            driver.applyNodeEdits(extraBounds, emptyList(), stop).lpRejection(stop)?.let { return it }
        }

        // 6. Incrementally build linear estimators ONLY for operators whose operand boxes tightened
        //    meaningfully relative to the active synced path, plus newly active guarded rows.
        //    At non-root nodes in numerical mode, defer unfixed-operand envelope refreshes to `separateNodeCuts`
        //    so non-violated or bound-pruned nodes preserve the live simplex LU factorization.
        val refreshedCols = collectRefreshedEstimatorColumns()
        val opRows = buildIncrementalEstimatorRows(refreshedCols, stop, deferUnfixed = numericalMode && node.depth > 0)
        val guardedLocalRows = buildActiveGuardedLocalRows(newlyActiveGuarded)
        val estimatorRows = when {
            opRows.isEmpty() -> guardedLocalRows
            guardedLocalRows.isEmpty() -> opRows
            else -> opRows + guardedLocalRows
        }
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        if (estimatorRows.isNotEmpty()) {
            driver.applyNodeEdits(emptyList(), estimatorRows, stop).lpRejection(stop)?.let { return it }
        }
        commitSyncedState(driver.solver.state.depth, refreshedCols, newlyActiveGuardedIndices)
        recordSyncedDualBoundCap(driver.solver.state.depth, syncDualBoundCap)
        if (cp != null && extraBounds.isNotEmpty()) {
            cpTrail?.retainPins()
        }

        return BnbPropagationOutcome.Consistent(extraBounds, estimatorRows, dualBoundCap = syncDualBoundCap)
    }

    // Never push a cutoff upper bound on a single-column minimization objective into the node LP:
    // it cannot improve the LP lower bound and turns bound-prunable nodes near cutoff + margin
    // into unrefutable INFEASIBLE_CANDIDATE fallbacks. Returns true if only that bound changed.
    private fun restoreCutoffObjectiveBound(preCutoffObjBox: RealBox?, changedColumns: IntArray): Boolean {
        if (preCutoffObjBox == null) return false
        val cur = nodeBoxes[singleObjColumn]
        nodeBoxes[singleObjColumn] = if (singleObjPositive) {
            RealBox(cur.lower, preCutoffObjBox.upper)
        } else {
            RealBox(preCutoffObjBox.lower, cur.upper)
        }
        return changedColumns.size == 1 && changedColumns[0] == singleObjColumn
    }

    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult =
        solveNodeLp(node, warm, stop) { false }

    override fun solveNodeLp(
        node: BnbNode,
        warm: Basis?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        if (!numericalMode || !driver.hasPendingFloat(node)) sink.lp.observeNodePass()
        if (!numericalMode) {
            sink.lp.observeSolve()
            return solveExactNodeLp(node, warm, stop.includingStop(ExecutionControl { shouldPause() }))
        }
        val allowance = spatialNodeLpAllowance()
        lastPauseCallback = shouldPause
        val outcome = driver.solveNodeFloat(
            node, warm, stop, sink.lp, shouldPause, allowance = allowance,
        )
        if (outcome.paused) return cancelledNodeLp(outcome.pivots, paused = true)
        yieldedNodeLp = node.takeIf {
            allowance != null && (outcome.termination == LpFloatTermination.PIVOTS ||
                outcome.termination == LpFloatTermination.WORK ||
                outcome.termination == LpFloatTermination.NUMERICAL)
        }
        return interpretNumericalLpResult(node, outcome.termination, outcome.result, outcome.pivots, stop)
    }

    private fun spatialNodeLpAllowance(): LpFloatAllowance? {
        val t = config.tuning
        val stateModel = driver.solver.state.model
        val iterations = if (t.spatialNodeLpPivotFactor == 0 && t.spatialNodeLpPivotBase == 0) {
            0
        } else {
            val scaled = t.spatialNodeLpPivotFactor.toLong() * (stateModel.m.toLong() + stateModel.numVars) +
                t.spatialNodeLpPivotBase.toLong()
            scaled.coerceIn(1L, Int.MAX_VALUE.toLong()).toInt()
        }
        val restarts = t.spatialNodeLpMaxRestarts
        if (iterations == 0 && restarts == 0) return null
        return LpFloatAllowance(work = 0L, iterations = iterations, restarts = restarts)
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
                stop() -> cancelledNodeLp(iters)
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
            LpFloatTermination.CANCELLED -> cancelledNodeLp(iters)
            else -> if (stop()) {
                cancelledNodeLp(iters)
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
                cancelledNodeLp(iters)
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
                            tuning = solveContext.tuning,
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
    ): Any? = checkUnboundedRay?.invoke(result.primal, graph.reconstructDirection(result.direction), stop)

    override fun unboundedIncumbent(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        if (!numericalMode || result.primal.size < graph.numColumns) return null
        val point = roundDiscreteAndRepair(result.primal, stop) ?: return null
        val accepted = tryWitness(point, null, stop) ?: return null
        return accepted.feasible(canCloseLeaf = false)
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
        if (obbtChanges.isNotEmpty()) return tightenedBranch(node, obbtChanges)
        // 3. Otherwise split an open nonlinear argument at a finite pivot (0 or LP coordinate).
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col]) continue
            if (isColumnBounded(col)) continue
            if (graph.columns[col].kind == BnbColumnKind.INTEGER) {
                val box = nodeBoxes[col]
                val p = result.primal.getOrElse(col) { 0.0 }
                val below = openIntegerSplit(col, box, p) ?: continue
                return integerSplitBranch(node, col, below + 0.5, below, BnbBranchSource.ADAPTER)
            }
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            splitOpenRealColumn(node, col, result.primal)?.let { return it }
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
            restartLimit = config.tuning.spatialNodeLpMaxRestarts,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (initial.isFallback || initial.primal.size < graph.numColumns || stop()) return initial
        if (config.discreteSource && isFixedDiscretePoint()) return initial
        val cutTuning = config.cutTuning
        val maxRounds = cutTuning.defaultRootCutRounds
        val lazyCap = config.tuning.spatialLazyMcCormickMaxCutsPerRound
        val maxRootCuts = if (useLazyMcCormick) {
            maxOf(cutTuning.maxRootCuts, maxRounds * lazyCap)
        } else {
            cutTuning.maxRootCuts
        }
        val maxPerRound = if (useLazyMcCormick) {
            minOf(maxOf(cutTuning.maxRootCutsPerRound, lazyCap), maxRootCuts)
        } else {
            minOf(cutTuning.maxRootCutsPerRound, maxRootCuts)
        }
        val canSeparateMip = hasDiscreteColumns && !hasAnyToleranceSlack
        val canRunBoundedObbt = numericalMode && config.tuning.spatialBoundedObbtMaxColumns > 0 &&
            graph.ops.isNotEmpty() && graph.linearRows.isNotEmpty()
        if (maxRounds <= 0 || maxPerRound <= 0 ||
            (!quadraticCuts.hasStructure && !useLazyMcCormick && !canSeparateMip && !canRunBoundedObbt)
        ) {
            return initial
        }
        if (!numericalMode && config.satisfactionOnly) {
            val exactPrimal = (initial.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)
                ?.witness?.primal?.takeIf { it.size >= graph.numColumns }
            if (exactPrimal != null && inspectDiscreteFractionality(initial.primal).allIntegral) {
                tryWitness(initial.primal, exactPrimal, stop)?.let { accepted ->
                    preCutWitness = buildFeasibleOutcome(node, accepted, initial, isExactPoint = true)
                    return initial
                }
            }
        }
        val roundWorkLimit = perRoundCutWorkLimit(cutTuning.rootCutWorkLimit, maxRounds)
        var currentRes = initial
        var bestBound = initial.certifiedBound
        var bestExactBound = initial.exactBound
        var extraIterations = 0
        var totalAdded = 0
        var stalledRounds = 0
        var refinedAny = false

        if (quadraticCuts.hasStructure || useLazyMcCormick || canSeparateMip) {
            for (round in 0 until maxRounds) {
                val roundCap = minOf(maxPerRound, maxRootCuts - totalAdded)
                if (stop() || roundCap <= 0) break
                val lazyCuts = if (useLazyMcCormick) {
                    separateViolatedMcCormickRows(
                        primal = currentRes.primal,
                        globalCut = true,
                        maxCuts = minOf(roundCap, lazyCap),
                        stop = stop,
                    )
                } else {
                    emptyList()
                }
                val quadBudget = roundCap - lazyCuts.size
                val quadCuts = if (quadraticCuts.hasStructure && quadBudget > 0 && !stop()) {
                    separateQuadraticCutRows(
                        primal = currentRes.primal,
                        globalCut = true,
                        maxCuts = quadBudget,
                        workLimit = roundWorkLimit,
                        stop = stop,
                        bqpSeen = rootBqpSeen,
                        rltSeen = rootRltSeen,
                    )
                } else {
                    emptyList()
                }
                val mipBudget = quadBudget - quadCuts.size
                val mipCuts = if (canSeparateMip && mipBudget > 0 && !stop()) {
                    separateMipRootCutRows(currentRes, mipBudget, roundWorkLimit, stop)
                } else {
                    emptyList()
                }
                val cuts = ArrayList<BnbLocalRow>(lazyCuts.size + quadCuts.size + mipCuts.size).apply {
                    addAll(lazyCuts)
                    addAll(quadCuts)
                    addAll(mipCuts)
                }
                if (cuts.isEmpty()) break
                totalAdded += cuts.size
                tangentCutsAdded += lazyCuts.size
                quadraticCutsAdded += quadCuts.size
                sink.lp.observeCuts(cuts.size)
                when (driver.applyNodeEdits(emptyList(), cuts, stop)) {
                    false -> return BnbNodeLpResult.Infeasible(
                        exactCertified = !numericalMode, iterations = extraIterations,
                    )
                    null -> return BnbNodeLpResult.Indeterminate(
                        reason = if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                        iterations = extraIterations,
                    )
                    true -> Unit
                }
                val prevObjective = currentRes.objective
                when (val refined = solveNodeLp(node, currentRes.basis, stop)) {
                    is BnbNodeLpResult.Infeasible -> return BnbNodeLpResult.Infeasible(
                        exactCertified = refined.exactCertified,
                        evidence = refined.evidence,
                        iterations = extraIterations + refined.iterations,
                    )
                    is BnbNodeLpResult.Indeterminate -> {
                        extraIterations += refined.iterations
                        if (stop() || refined.paused) {
                            return BnbNodeLpResult.Indeterminate(
                                paused = refined.paused,
                                reason = refined.reason,
                                iterations = extraIterations,
                            )
                        }
                        break
                    }
                    is BnbNodeLpResult.Optimal -> {
                        extraIterations += refined.iterations
                        if (refined.certifiedBound.isFinite() && refined.certifiedBound > bestBound) {
                            bestBound = refined.certifiedBound
                        }
                        val refinedExact = refined.exactBound
                        if (refinedExact != null && (bestExactBound == null || refinedExact > bestExactBound)) {
                            bestExactBound = refinedExact
                        }
                        if (refined.isFallback || refined.primal.size < graph.numColumns) break
                        currentRes = refined
                        refinedAny = true
                        if (!config.satisfactionOnly && prevObjective.isFinite() && refined.objective.isFinite()) {
                            val gain = refined.objective - prevObjective
                            if (gain <= cutTuning.cutTailingOffRelative * maxOf(1.0, abs(prevObjective))) {
                                stalledRounds++
                                if (stalledRounds >= 2) break
                            } else {
                                stalledRounds = 0
                            }
                        }
                    }
                    is BnbNodeLpResult.Unbounded -> {
                        extraIterations += refined.iterations
                        break
                    }
                }
            }
        }

        // Work-funded bounded OBBT at root in numerical mode to tighten McCormick/secant boxes before branching.
        if (canRunBoundedObbt && !currentRes.isFallback && !stop()) {
            when (val obbt = runRootBoundedObbt(node, currentRes, stop)) {
                is BnbNodeLpResult.Infeasible -> return BnbNodeLpResult.Infeasible(
                    exactCertified = false,
                    evidence = obbt.evidence,
                    iterations = extraIterations + obbt.iterations,
                )
                is BnbNodeLpResult.Indeterminate -> {
                    extraIterations += obbt.iterations
                    if (stop() || obbt.paused) {
                        return BnbNodeLpResult.Indeterminate(
                            paused = obbt.paused,
                            reason = obbt.reason,
                            iterations = extraIterations,
                        )
                    }
                }
                is BnbNodeLpResult.Optimal -> {
                    if (obbt !== currentRes) {
                        extraIterations += obbt.iterations
                        if (obbt.certifiedBound.isFinite() && obbt.certifiedBound > bestBound) {
                            bestBound = obbt.certifiedBound
                        }
                        currentRes = obbt
                        refinedAny = true
                    }
                }
                is BnbNodeLpResult.Unbounded -> extraIterations += obbt.iterations
            }
        }

        if (!refinedAny && bestBound == initial.certifiedBound && bestExactBound == initial.exactBound) {
            return initial
        }
        return BnbNodeLpResult.Optimal(
            objective = currentRes.objective,
            certifiedBound = bestBound,
            exactBound = bestExactBound,
            primal = currentRes.primal,
            duals = currentRes.duals,
            basis = currentRes.basis,
            iterations = extraIterations,
            exactEvidence = currentRes.exactEvidence,
            isFallback = currentRes.isFallback,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        if (!numericalMode || config.satisfactionOnly || graph.objective == null ||
            result.isFallback || !cutoff.isFinite() || stop()
        ) {
            return BnbPropagationOutcome.Consistent()
        }
        val workingModel = driver.solver.state.ownerWorkingModel() ?: return BnbPropagationOutcome.Consistent()
        val cert = FloatDeductionCertificate.of(
            workingModel, result.duals, feasibilityTolerance = solveContext.feasibilityTolerance,
        ) ?: return BnbPropagationOutcome.Consistent()
        val lowerBound = if (hasAnyToleranceSlack) {
            obbtRelaxedDualBound(workingModel, cert, currentRowSlack()) ?: return BnbPropagationOutcome.Consistent()
        } else {
            cert.continuousLowerBound
        }
        if (!lowerBound.isFinite()) return BnbPropagationOutcome.Consistent()
        val roundingMargin = reducedCostGapRoundingMargin(cutoff, 0.0, lowerBound)
        val gap = cutoff - lowerBound + roundingMargin
        if (!gap.isFinite()) return BnbPropagationOutcome.Consistent()
        val fromExternal = externalCutoff() < bestLocalIncumbentObjective
        if (gap < -rcFixingTolerance) {
            if (fromExternal) dependedOnExternalCutoff = true
            return BnbPropagationOutcome.Infeasible()
        }
        val safeGap = maxOf(0.0, gap)
        val n = minOf(workingModel.n, graph.numColumns)
        val changes = ArrayList<BnbBoundChange>()
        val minImp = config.tuning.spatialMinImprovement
        for (col in 0 until n) {
            if (workingModel.fixed(col)) continue
            val rc = cert.reducedCost(col)
            if (!rc.isFinite() || abs(rc) <= rcFixingTolerance) continue
            val moveLimit = safeGap / abs(rc)
            if (!moveLimit.isFinite()) continue
            val spec = graph.columns[col]
            val box = nodeBoxes[col]
            if (rc > 0.0) {
                if (!box.lower.isFinite()) continue
                val nextHi = if (spec.kind != BnbColumnKind.REAL) {
                    val intMove = floor(moveLimit.nextUp() + rcFixingSafety)
                    if (intMove < 0.0) continue
                    floor(outwardAddUpper(box.lower, intMove))
                } else {
                    val padded = (moveLimit.nextUp() + rcFixingSafety * maxOf(1.0, abs(box.lower))).nextUp()
                    outwardAddUpper(box.lower, padded)
                }
                if (!nextHi.isFinite()) continue
                if (nextHi < box.lower) {
                    if (fromExternal) dependedOnExternalCutoff = true
                    return BnbPropagationOutcome.Infeasible()
                }
                if (nextHi >= box.upper || abs(nextHi) > maxFbbtLpBound) continue
                val tightened = RealBox(box.lower, nextHi)
                if (spec.kind == BnbColumnKind.REAL &&
                    !shouldRefreshNumericalBox(box, tightened, minImp)
                ) {
                    continue
                }
                val bf = BigFraction.ofDouble(nextHi)?.takeIf { it.fitsSpatialLp() } ?: continue
                changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(bf)))
            } else {
                if (!box.upper.isFinite()) continue
                val nextLo = if (spec.kind != BnbColumnKind.REAL) {
                    val intMove = floor(moveLimit.nextUp() + rcFixingSafety)
                    if (intMove < 0.0) continue
                    ceil(outwardAddLower(box.upper, -intMove))
                } else {
                    val padded = (moveLimit.nextUp() + rcFixingSafety * maxOf(1.0, abs(box.upper))).nextUp()
                    outwardAddLower(box.upper, -padded)
                }
                if (!nextLo.isFinite()) continue
                if (nextLo > box.upper) {
                    if (fromExternal) dependedOnExternalCutoff = true
                    return BnbPropagationOutcome.Infeasible()
                }
                if (nextLo <= box.lower || abs(nextLo) > maxFbbtLpBound) continue
                val tightened = RealBox(nextLo, box.upper)
                if (spec.kind == BnbColumnKind.REAL &&
                    !shouldRefreshNumericalBox(box, tightened, minImp)
                ) {
                    continue
                }
                val bf = BigFraction.ofDouble(nextLo)?.takeIf { it.fitsSpatialLp() } ?: continue
                changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(bf)))
            }
        }
        if (changes.isEmpty()) return BnbPropagationOutcome.Consistent()
        val cp = session
        if (cp != null) {
            when (applyBoundsToCp(cp, changes)) {
                true -> Unit
                false -> {
                    if (fromExternal) dependedOnExternalCutoff = true
                    return BnbPropagationOutcome.Infeasible()
                }
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
        }
        driver.applyNodeEdits(changes, emptyList(), stop).lpRejection(stop)?.let {
            if (it is BnbPropagationOutcome.Infeasible && fromExternal) dependedOnExternalCutoff = true
            return it
        }
        if (cp != null) cpTrail?.retainPins(cutoffRelative = true)
        for (change in changes) {
            val c = change.column
            val v = change.bound.approximation
            val old = nodeBoxes[c]
            nodeBoxes[c] = if (change.upper) {
                RealBox(old.lower, minOf(old.upper, v))
            } else {
                RealBox(maxOf(old.lower, v), old.upper)
            }
        }
        sink.lp.observeFix()
        recordSyncedDualBoundCap(driver.solver.state.depth, cutoff)
        if (fromExternal) dependedOnExternalCutoff = true
        return BnbPropagationOutcome.Consistent(changes, dualBoundCap = cutoff)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun separateNodeCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (initial.isFallback || initial.primal.size < graph.numColumns || config.maxTangentRoundsPerNode <= 0) {
            return initial
        }
        if (config.discreteSource && isFixedDiscretePoint()) return initial
        var currentRes = initial
        var currentPrimal = initial.primal
        var currentExactPrimal =
            (initial.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)
                ?.witness?.primal?.takeIf { it.size >= graph.numColumns }
        // In exact satisfaction mode, test the initial LP primal point before spending tangent work.
        if (!numericalMode && config.satisfactionOnly && currentExactPrimal != null &&
            inspectDiscreteFractionality(currentPrimal).allIntegral
        ) {
            tryWitness(currentPrimal, currentExactPrimal, stop)?.let { accepted ->
                preCutWitness = buildFeasibleOutcome(node, accepted, initial, isExactPoint = true)
                return initial
            }
        }
        var bestBound = initial.certifiedBound
        var bestExactBound = initial.exactBound
        var extraIterations = 0
        var refinedAny = false

        for (round in 0 until config.maxTangentRoundsPerNode) {
            if (stop()) return cancelledNodeLp(extraIterations)
            val tangentCuts = separateViolatedTangents(node.depth, currentPrimal, currentExactPrimal, stop)
            val lazyMcCormickCuts = if (useLazyMcCormick && !stop()) {
                separateViolatedMcCormickRows(
                    primal = currentPrimal,
                    globalCut = node.depth == 0,
                    maxCuts = config.tuning.spatialLazyMcCormickMaxCutsPerRound,
                    stop = stop,
                )
            } else {
                emptyList()
            }
            val quadCuts = if (round == 0 && node.depth in 1..config.tuning.spatialNodeBqpRltMaxDepth &&
                config.tuning.spatialNodeBqpRltMaxCuts > 0 && quadraticCuts.hasStructure && !stop()
            ) {
                separateQuadraticCutRows(
                    primal = currentPrimal,
                    globalCut = false,
                    maxCuts = config.tuning.spatialNodeBqpRltMaxCuts,
                    workLimit = config.cutTuning.rootCutRoundWorkLimit,
                    stop = stop,
                    bqpSeen = null,
                    rltSeen = null,
                )
            } else {
                emptyList()
            }
            val cuts = ArrayList<BnbLocalRow>(tangentCuts.size + lazyMcCormickCuts.size + quadCuts.size).apply {
                addAll(tangentCuts)
                addAll(lazyMcCormickCuts)
                addAll(quadCuts)
            }
            if (cuts.isEmpty()) break
            tangentCutsAdded += tangentCuts.size + lazyMcCormickCuts.size
            if (quadCuts.isNotEmpty()) {
                quadraticCutsAdded += quadCuts.size
                sink.lp.observeCuts(quadCuts.size)
            }
            when (driver.applyNodeEdits(emptyList(), cuts, stop)) {
                false -> return BnbNodeLpResult.Infeasible(
                    exactCertified = !numericalMode, iterations = extraIterations,
                )
                null -> return BnbNodeLpResult.Indeterminate(
                    reason = if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                    iterations = extraIterations,
                )
                true -> Unit
            }
            when (val refined = solveNodeLp(node, currentRes.basis, stop)) {
                is BnbNodeLpResult.Infeasible -> return BnbNodeLpResult.Infeasible(
                    exactCertified = refined.exactCertified,
                    evidence = refined.evidence,
                    iterations = extraIterations + refined.iterations,
                )
                is BnbNodeLpResult.Indeterminate -> {
                    extraIterations += refined.iterations
                    if (stop() || refined.paused) {
                        return BnbNodeLpResult.Indeterminate(
                            paused = refined.paused,
                            reason = refined.reason,
                            iterations = extraIterations,
                        )
                    }
                    break
                }
                is BnbNodeLpResult.Optimal -> {
                    extraIterations += refined.iterations
                    if (refined.certifiedBound.isFinite() && refined.certifiedBound > bestBound) {
                        bestBound = refined.certifiedBound
                    }
                    val refinedExact = refined.exactBound
                    if (refinedExact != null && (bestExactBound == null || refinedExact > bestExactBound)) {
                        bestExactBound = refinedExact
                    }
                    if (refined.isFallback || refined.primal.size < graph.numColumns) break
                    currentRes = refined
                    currentPrimal = refined.primal
                    currentExactPrimal =
                        (refined.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)
                            ?.witness?.primal?.takeIf { it.size >= graph.numColumns }
                    refinedAny = true
                }
                is BnbNodeLpResult.Unbounded -> {
                    extraIterations += refined.iterations
                    break
                }
            }
        }
        if (!refinedAny && bestBound == initial.certifiedBound && bestExactBound == initial.exactBound) {
            return initial
        }
        return BnbNodeLpResult.Optimal(
            objective = currentRes.objective,
            certifiedBound = bestBound,
            exactBound = bestExactBound,
            primal = currentRes.primal,
            duals = currentRes.duals,
            basis = currentRes.basis,
            iterations = extraIterations,
            exactEvidence = currentRes.exactEvidence,
            isFallback = currentRes.isFallback,
        )
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        preCutWitness?.let {
            preCutWitness = null
            return it
        }
        if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)
        checkFixedDiscretePoint(stop)?.let { return it }
        val currentPrimal = result.primal
        val currentExactPrimal =
            (result.exactEvidence as? com.eignex.klause.lp.engine.CertifiedLpResult)
                ?.witness?.primal?.takeIf { it.size >= graph.numColumns }

        // 1. Inspect discrete integrality and check original-source witnesses (primal + repaired).
        val discreteInfo = inspectDiscreteFractionality(currentPrimal)
        var nonClosingIncumbent: BnbIncumbentCheck.Feasible? = null
        if (currentPrimal.size >= graph.numColumns) {
            val candidate = if (discreteInfo.allIntegral) {
                tryIntegralPrimalCandidates(node, currentPrimal, currentExactPrimal, result, stop)
            } else {
                tryFractionalDiscretePrimalCandidates(node, currentPrimal, result, stop)
            }
            if (candidate != null) {
                if (candidate.canCloseLeaf || config.satisfactionOnly) return candidate
                nonClosingIncumbent = candidate
            }
        }

        fun finish(next: BnbIncumbentCheck): BnbIncumbentCheck {
            val inc = nonClosingIncumbent ?: return next
            return inc.copy(followUp = next)
        }

        if (numericalMode && opensPastFiniteValues()) {
            return finish(unresolvedOrRetryYieldedLp(node, result, stop))
        }

        // 2. Branch on any unfixed guarded-row activator whose guarded row is currently violated,
        //    so discrete guards (e.g. float_ne selectors) are never starved behind unrelated nonlinear splits.
        if (discreteInfo.allIntegral && hasViolatedUnfixedGuardedRow(currentPrimal)) {
            findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
                return finish(BnbIncumbentCheck.NeedsBranching(it))
            }
        }

        // 3. Evaluate nonlinear operator violations and choose between spatial real split and discrete split.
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
            if (splitBranch != null) return finish(BnbIncumbentCheck.NeedsBranching(splitBranch))
            // Violation exists but every operand of the worst op hit the minimum box width floor.
            // If discrete coordinates are still fractional, let the discrete brancher split them first.
            if (!discreteInfo.allIntegral) {
                return finish(BnbIncumbentCheck.NeedsBranching(null))
            }
            // All discrete coordinates are integral and violated nonlinear ops can no longer be split:
            // check if any other violated op still has a splittable nonlinear real argument.
            val altBranch = findAnySplittableNonlinearBranch(node, currentPrimal)
            if (altBranch != null) return finish(BnbIncumbentCheck.NeedsBranching(altBranch))

            // Rule 4: minimum box width or uncloseable open side -> mark unresolved leaf, NEVER silently prune.
            return finish(unresolvedOrRetryYieldedLp(node, result, stop))
        }

        if (!discreteInfo.allIntegral) {
            return finish(BnbIncumbentCheck.NeedsBranching(null))
        }

        // Discrete coordinates are integral and no nonlinear op violated beyond tolerance, yet source check failed
        // (for instance a slightly tighter original residual, unfixed guarded-row activator, or strict boundary).
        findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
            return finish(BnbIncumbentCheck.NeedsBranching(it))
        }
        val fallbackSpatial = findAnySplittableNonlinearBranch(node, currentPrimal)
        if (fallbackSpatial != null) {
            return finish(BnbIncumbentCheck.NeedsBranching(fallbackSpatial))
        }
        val fallback = fallbackBranch(node, result, stop)
        if (fallback != null) {
            return finish(BnbIncumbentCheck.NeedsBranching(fallback))
        }
        return finish(unresolvedOrRetryYieldedLp(node, result, stop))
    }

    private fun isFixedDiscretePoint(): Boolean {
        for (col in 0 until graph.numColumns) {
            if (graph.columns[col].kind == BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (!box.isPoint || abs(box.lower) > MAX_EXACT_INTEGER_DOUBLE) return false
        }
        return true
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
            is SpatialWitnessOutcome.Accepted -> outcome.feasible(canCloseLeaf = true)
            SpatialWitnessOutcome.Refuted -> BnbIncumbentCheck.Infeasible
            SpatialWitnessOutcome.Rejected -> null
        }
    }

    @Suppress("ReturnCount")
    private fun unresolvedOrRetryYieldedLp(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (!numericalMode || !result.isFallback || yieldedNodeLp !== node || stop()) {
            return unresolvedLeaf(node, result)
        }
        yieldedNodeLp = null
        val pause = lastPauseCallback
        lastPauseCallback = null
        // Before declaring an unsplittable leaf unresolved, finish the yielded LP under the
        // containing solve budget so no deduction is dropped while solve work remains.
        val outcome = driver.solveNodeFloat(
            node, warm = null, stop = stop, stats = sink.lp, pause = pause, allowance = null,
        )
        if (outcome.paused) return BnbIncumbentCheck.Paused
        return when (val escalated = interpretNumericalLpResult(
            node, outcome.termination, outcome.result, outcome.pivots, stop,
        )) {
            is BnbNodeLpResult.Infeasible -> BnbIncumbentCheck.Infeasible
            is BnbNodeLpResult.Indeterminate -> BnbIncumbentCheck.Indeterminate(escalated.reason)
            is BnbNodeLpResult.Unbounded -> {
                checkUnbounded(node, escalated, stop)?.let { return BnbIncumbentCheck.Unbounded(it) }
                unboundedIncumbent(node, escalated, stop)?.let { return it }
                onUnboundedRelaxation(node, escalated, stop)?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                unresolvedLeaf(node, result)
            }
            is BnbNodeLpResult.Optimal -> if (escalated.isFallback) {
                unresolvedLeaf(node, escalated)
            } else {
                when (val separated = separateNodeCuts(node, escalated, stop)) {
                    is BnbNodeLpResult.Infeasible -> BnbIncumbentCheck.Infeasible
                    is BnbNodeLpResult.Indeterminate -> if (separated.paused) {
                        BnbIncumbentCheck.Paused
                    } else {
                        BnbIncumbentCheck.Indeterminate(separated.reason)
                    }
                    is BnbNodeLpResult.Unbounded -> {
                        checkUnbounded(node, separated, stop)?.let { return BnbIncumbentCheck.Unbounded(it) }
                        unboundedIncumbent(node, separated, stop)?.let { return it }
                        onUnboundedRelaxation(node, separated, stop)?.let {
                            return BnbIncumbentCheck.NeedsBranching(it)
                        }
                        unresolvedLeaf(node, escalated)
                    }
                    is BnbNodeLpResult.Optimal -> checkPrimalPoint(node, separated, stop)
                }
            }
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
            val p = result.primal.getOrElse(col) { 0.0 }
            if (!box.isBounded) {
                val fl = openIntegerSplit(col, box, p) ?: continue
                return integerSplitBranch(node, col, fl + 0.5, fl, BnbBranchSource.FALLBACK)
            }
            if (box.upper - box.lower >= 1.0 - config.integralityTolerance) {
                val mid = boundedIntegerSplit(col, box, box.midpoint()) ?: continue
                return integerSplitBranch(node, col, mid + 0.5, mid, BnbBranchSource.FALLBACK)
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
    ): List<BnbBranchChild> = integerBranchChildren(
        column = column,
        floorValue = floorValue,
        fraction = (value - floorValue.toDouble()).coerceIn(0.0, 1.0),
        preferUpper = preferUpper,
        downState = node.adapterState,
        upState = node.adapterState,
        downEstimate = downEstimate,
        upEstimate = upEstimate,
        dualBoundCap = node.dualBoundCap,
    )

    private fun integerSplitBranch(
        node: BnbNode,
        column: Int,
        value: Double,
        floorValue: Long,
        source: BnbBranchSource,
    ) = BnbBranch(
        children = splitInteger(node, column, value, floorValue, node.dualBound, node.dualBound, preferUpper = false),
        source = source,
        column = column,
    )

    override fun close() {
        cpTrail?.clear()
        session?.releaseRetainedState()
        driver.close()
    }

    // -------------------------------------------------------------------------
    // Helpers
    // -------------------------------------------------------------------------

    private fun buildFeasibleOutcome(
        node: BnbNode,
        accepted: SpatialWitnessOutcome.Accepted,
        res: BnbNodeLpResult.Optimal,
        isExactPoint: Boolean,
    ): BnbIncumbentCheck.Feasible {
        val effectiveBound = maxOf(node.dualBound, res.certifiedBound)
        val nodeExact = node.exactDualBound
        val resExact = res.exactBound
        val effectiveExact = when {
            resExact == null -> nodeExact
            nodeExact == null -> resExact
            resExact > nodeExact -> resExact
            else -> nodeExact
        }
        val canClose = config.satisfactionOnly || (
            isExactPoint && effectiveExact != null && accepted.exactObjective != null &&
                effectiveExact >= accepted.exactObjective
            ) || (
            effectiveBound.isFinite() &&
                closesGap(accepted.objective, accepted.exactObjective, effectiveBound, effectiveExact)
            )
        return accepted.feasible(canClose)
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun tryIntegralPrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        fun tryPoint(pt: DoubleArray, exact: List<BigFraction>? = null): BnbIncumbentCheck.Feasible? =
            tryWitness(pt, exact, stop)?.let { buildFeasibleOutcome(node, it, lpResult, isExactPoint = exact != null) }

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
        val repairedBase = graph.repairForwardNumerical(base, stop)
        if (numericalMode) {
            pullOperatorsIntoResidualBand(base, repairedBase)?.let { tryPoint(it)?.let { ok -> return ok } }
        }
        tryPoint(repairedBase)?.let { return it }
        if (numericalMode) {
            repairInverseNumerical(base, stop)?.let { tryPoint(it)?.let { ok -> return ok } }
            for (slack in doubleArrayOf(0.0, 0.85)) {
                projectOntoRelaxedLinearRows(base, slack)?.let { tryRepaired(it)?.let { ok -> return ok } }
            }
            tryPolished(base, ::tryPoint, ::tryRepaired, stop)?.let { return it }
            tryPolished(repairedBase, ::tryPoint, ::tryRepaired, stop)?.let { return it }
            if (!bestLocalIncumbentObjective.isFinite() && !stop() &&
                (node.depth == 0 || integralMultistartChecks++ % config.tuning.spatialMultistartPolishCadence == 0L)
            ) {
                tryMultistartContinuousPolish(base, ::tryPoint, ::tryRepaired, stop)?.let { return it }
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

    private fun tryPolished(
        start: DoubleArray,
        tryPoint: (DoubleArray, List<BigFraction>?) -> BnbIncumbentCheck.Feasible?,
        tryRepaired: (DoubleArray, Boolean) -> BnbIncumbentCheck.Feasible?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val polished = pointPolish.polish(start, stop) ?: return null
        return tryPoint(polished, null) ?: tryRepaired(polished, true)
    }

    @Suppress("ReturnCount")
    private fun tryMultistartContinuousPolish(
        base: DoubleArray,
        tryPoint: (DoubleArray, List<BigFraction>?) -> BnbIncumbentCheck.Feasible?,
        tryRepaired: (DoubleArray, Boolean) -> BnbIncumbentCheck.Feasible?,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val mid = boxMidpointPrimal()
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind != BnbColumnKind.REAL) mid[c] = base[c]
        }
        val midRepaired = graph.repairForwardNumerical(mid, stop)
        tryPoint(midRepaired, null)?.let { return it }
        tryPolished(midRepaired, tryPoint, tryRepaired, stop)?.let { return it }
        if (stop()) return null
        val blend = DoubleArray(graph.numColumns) { c ->
            if (graph.columns[c].kind == BnbColumnKind.REAL && base[c].isFinite() && mid[c].isFinite()) {
                0.5 * (base[c] + mid[c])
            } else {
                base[c]
            }
        }
        val blendRepaired = graph.repairForwardNumerical(blend, stop)
        tryPoint(blendRepaired, null)?.let { return it }
        return tryPolished(blendRepaired, tryPoint, tryRepaired, stop)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun tryFractionalDiscretePrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val rounded = roundDiscreteAndRepair(primal, stop)
        if (rounded != null) {
            tryWitness(rounded, null, stop)?.let {
                return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
            }
            if (numericalMode && !stop() &&
                (!bestLocalIncumbentObjective.isFinite() || node.depth <= config.tuning.roundingHeuristicFullDepth)
            ) {
                pointPolish.polish(rounded, stop)?.let { polished ->
                    tryWitness(polished, null, stop)?.let {
                        return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
                    }
                    val repaired = graph.repairForwardNumerical(polished, stop)
                    tryWitness(repaired, null, stop)?.let {
                        return buildFeasibleOutcome(node, it, lpResult, isExactPoint = false)
                    }
                }
            }
        }
        if (!numericalMode || stop() || lpResult.isFallback) return null
        val checkIndex = fractionalPrimalChecks++
        val hasIncumbent = bestLocalIncumbentObjective.isFinite()
        val stepIters = config.tuning.spatialPrimalDiveStepIterations
        val maxDiveSteps = config.tuning.spatialPrimalDiveMaxSteps
        if (stepIters <= 0) return null

        val completionCadence = if (hasIncumbent) {
            config.tuning.spatialPrimalCompletionIncumbentCadence
        } else {
            config.tuning.spatialPrimalCompletionCadence
        }
        val runCompletion = node.depth == 0 ||
            node.depth <= config.tuning.roundingHeuristicFullDepth ||
            checkIndex % completionCadence == 0L
        if (runCompletion) {
            tryFixedDiscreteLpCompletion(node, primal, lpResult, stepIters, stop)?.let { return it }
        }
        if (stop() || maxDiveSteps <= 0) return null
        val diveCadence = if (hasIncumbent) {
            config.tuning.spatialPrimalDiveIncumbentCadence
        } else {
            config.tuning.spatialPrimalDiveCadence
        }
        if (node.depth == 0 || checkIndex % diveCadence == 0L) {
            trySpatialLpRoundingDive(node, primal, lpResult, maxDiveSteps, stepIters, stop)?.let { return it }
        }
        return null
    }

    @Suppress("ReturnCount")
    private fun tryFixedDiscreteLpCompletion(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stepIterations: Int,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val fixBounds = ArrayList<BnbBoundChange>()
        for (c in 0 until graph.numColumns) {
            if (graph.columns[c].kind == BnbColumnKind.REAL || nodeBoxes[c].isPoint) continue
            val target = roundedDiscreteTarget(c, primal[c]) ?: return null
            val num = ExactLpNumber.of(target)
            fixBounds.add(BnbBoundChange(c, upper = false, num))
            fixBounds.add(BnbBoundChange(c, upper = true, num))
        }
        if (fixBounds.isEmpty()) return null
        return driver.withPrimalScope(lpResult.basis, stop) { lpScope ->
            val step = lpScope.assertBoundsAndSolve(fixBounds, 0L, stepIterations, stop)
            val completed = (step as? LpDiveStep.Optimal)?.result?.primal ?: return@withPrimalScope null
            if (completed.size < graph.numColumns) return@withPrimalScope null
            tryIntegralPrimalCandidates(node, completed, null, lpResult, stop)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun trySpatialLpRoundingDive(
        node: BnbNode,
        initialPrimal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        maxSteps: Int,
        stepIterations: Int,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? = driver.withPrimalScope(lpResult.basis, stop) { lpScope ->
        var curPrimal = initialPrimal
        val fixed = BooleanArray(graph.numColumns) { c ->
            graph.columns[c].kind != BnbColumnKind.REAL && nodeBoxes[c].isPoint
        }
        val fracCols = IntArrayList()
        val fracDists = DoubleArray(graph.numColumns)
        for (step in 0 until maxSteps) {
            if (stop() || curPrimal.size < graph.numColumns) return@withPrimalScope null
            fracCols.clear()
            for (c in 0 until graph.numColumns) {
                if (graph.columns[c].kind == BnbColumnKind.REAL || fixed[c]) continue
                val v = curPrimal[c]
                if (!v.isFinite()) return@withPrimalScope null
                val dist = abs(v - round(v))
                if (dist > config.integralityTolerance) {
                    fracDists[c] = dist
                    fracCols.add(c)
                }
            }
            if (fracCols.size == 0) {
                return@withPrimalScope tryIntegralPrimalCandidates(node, curPrimal, null, lpResult, stop)
            }
            val order = argsortBy(fracCols.size) { a, b -> fracDists[fracCols[a]].compareTo(fracDists[fracCols[b]]) }
            val remaining = maxSteps - step
            val batchSize = if (fracCols.size <= remaining) {
                1
            } else {
                minOf(fracCols.size, (fracCols.size + remaining - 1) / remaining)
            }
            val batchBounds = ArrayList<BnbBoundChange>(batchSize * 2)
            val chosen = IntArray(batchSize)
            var chosenCount = 0
            for (k in 0 until batchSize) {
                val col = fracCols[order[k]]
                val target = roundedDiscreteTarget(col, curPrimal[col]) ?: return@withPrimalScope null
                val num = ExactLpNumber.of(target)
                batchBounds.add(BnbBoundChange(col, upper = false, num))
                batchBounds.add(BnbBoundChange(col, upper = true, num))
                chosen[chosenCount++] = col
            }
            val saved = lpScope.pushScope(stop)
            if (saved < 0) return@withPrimalScope null
            when (val res = lpScope.assertBoundsAndSolve(batchBounds, 0L, stepIterations, stop)) {
                is LpDiveStep.Optimal -> {
                    curPrimal = res.result.primal
                    for (k in 0 until chosenCount) fixed[chosen[k]] = true
                }
                LpDiveStep.Infeasible -> {
                    lpScope.popScope(saved)
                    val bestCol = chosen[0]
                    val pref = roundedDiscreteTarget(bestCol, curPrimal[bestCol]) ?: return@withPrimalScope null
                    if (chosenCount > 1) {
                        val singleSaved = lpScope.pushScope(stop)
                        if (singleSaved < 0) return@withPrimalScope null
                        val prefNum = ExactLpNumber.of(pref)
                        val prefBounds = listOf(
                            BnbBoundChange(bestCol, upper = false, prefNum),
                            BnbBoundChange(bestCol, upper = true, prefNum),
                        )
                        val singleRes = lpScope.assertBoundsAndSolve(prefBounds, 0L, stepIterations, stop)
                        if (singleRes is LpDiveStep.Optimal) {
                            curPrimal = singleRes.result.primal
                            fixed[bestCol] = true
                            continue
                        }
                        lpScope.popScope(singleSaved)
                    }
                    val alt = alternateDiscreteTarget(bestCol, curPrimal[bestCol], pref)
                        ?: return@withPrimalScope null
                    val altNum = ExactLpNumber.of(alt)
                    val altBounds = listOf(
                        BnbBoundChange(bestCol, upper = false, altNum),
                        BnbBoundChange(bestCol, upper = true, altNum),
                    )
                    val altRes = lpScope.assertBoundsAndSolve(altBounds, 0L, stepIterations, stop)
                    if (altRes is LpDiveStep.Optimal) {
                        curPrimal = altRes.result.primal
                        fixed[bestCol] = true
                    } else {
                        return@withPrimalScope null
                    }
                }
                LpDiveStep.Stopped -> return@withPrimalScope null
            }
        }
        if (curPrimal.size >= graph.numColumns && inspectDiscreteFractionality(curPrimal).allIntegral) {
            tryIntegralPrimalCandidates(node, curPrimal, null, lpResult, stop)
        } else {
            null
        }
    }

    @Suppress("ReturnCount")
    private fun roundedDiscreteTarget(col: Int, rawValue: Double): Long? {
        if (!rawValue.isFinite() || abs(rawValue) >= MAX_EXACT_INTEGER_DOUBLE) return null
        val box = nodeBoxes[col]
        val lo = if (box.lower.isFinite()) ceil(box.lower - config.integralityTolerance) else Double.NEGATIVE_INFINITY
        val hi = if (box.upper.isFinite()) floor(box.upper + config.integralityTolerance) else Double.POSITIVE_INFINITY
        if (lo > hi) return null
        val rounded = round(rawValue).coerceIn(lo, hi)
        if (!rounded.isFinite() || abs(rounded) >= MAX_EXACT_INTEGER_DOUBLE) return null
        return rounded.toLong()
    }

    private fun alternateDiscreteTarget(col: Int, rawValue: Double, preferred: Long): Long? {
        val box = nodeBoxes[col]
        val lo = if (box.lower.isFinite()) ceil(box.lower - config.integralityTolerance) else Double.NEGATIVE_INFINITY
        val hi = if (box.upper.isFinite()) floor(box.upper + config.integralityTolerance) else Double.POSITIVE_INFINITY
        val alt = if (rawValue >= preferred.toDouble()) preferred + 1L else preferred - 1L
        val altD = alt.toDouble()
        return alt.takeIf { altD >= lo && altD <= hi && abs(altD) < MAX_EXACT_INTEGER_DOUBLE }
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
        val tol = spatialStrictBoundaryMargin(config.feasibilityTolerance)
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
        val bandTol = spatialNarrowBandTolerance(config.feasibilityTolerance)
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
        return cVal.isFinite() && pVal.isFinite() &&
            cVal <= pVal + SPATIAL_CENTERED_OBJECTIVE_TOL * maxOf(1.0, abs(pVal))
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
        if (primal.size < graph.numColumns) {
            val hasUnfixedDiscrete = (0 until graph.numColumns).any { c ->
                graph.columns[c].kind != BnbColumnKind.REAL &&
                    (!nodeBoxes[c].isBounded || nodeBoxes[c].upper - nodeBoxes[c].lower > config.integralityTolerance)
            }
            return DiscreteFractionalInfo(!hasUnfixedDiscrete, if (hasUnfixedDiscrete) 0.5 else 0.0)
        }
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
        if (numericalMode) spatialViolationTolerance(config.feasibilityTolerance) * maxOf(1.0, scale) else 0.0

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

    private fun isColumnBounded(col: Int): Boolean =
        if (numericalMode) nodeBoxes[col].isBounded else nodeExactBoxes[col].isBounded

    private fun exactBoundedWidth(col: Int): BigFraction? {
        val exBox = nodeExactBoxes[col]
        val lo = exBox.lower
        val hi = exBox.upper
        return if (lo != null && hi != null && lo < hi) hi - lo else null
    }

    private fun selectNumericalRealColumn(arguments: IntArray, primal: DoubleArray): Int {
        var bestCol = -1
        var bestScore = -1.0
        val ps = pseudocosts
        for (arg in arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[arg]
            if (!box.isBounded) return arg
            val w = box.width
            if (w.isFinite() && w <= config.minBoxWidth(box.lower, box.upper)) continue
            val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(arg) { box.midpoint() }) ?: continue
            val score = if (ps != null) {
                val frac = boxFraction(box, pivot)
                ps.score(ps.estimatedDownGain(arg, frac), ps.estimatedUpGain(arg, frac)) * w
            } else {
                w
            }
            if (score > bestScore) {
                bestScore = score
                bestCol = arg
            }
        }
        return bestCol
    }

    private fun selectExactRealColumn(arguments: IntArray): Int {
        var bestCol = -1
        var bestWidth: BigFraction? = null
        for (arg in arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.REAL) continue
            if (!nodeExactBoxes[arg].isBounded) return arg
            val w = exactBoundedWidth(arg) ?: continue
            if (bestWidth == null || w > bestWidth) {
                bestWidth = w
                bestCol = arg
            }
        }
        return bestCol
    }

    private fun buildSpatialBranchForViolation(
        node: BnbNode,
        violation: OpViolation,
        primal: DoubleArray,
        stop: ExecutionControl,
    ): BnbBranch? {
        val op = graph.ops[violation.opIndex]
        val bestCol = if (numericalMode) {
            selectNumericalRealColumn(op.arguments, primal)
        } else {
            selectExactRealColumn(op.arguments)
        }
        return when {
            bestCol < 0 -> buildIntegerOperandSplitBranch(node, op, primal)
            isColumnBounded(bestCol) -> splitBoundedRealColumn(node, bestCol, primal)
            else -> {
                val obbt = probeColumnObbt(bestCol, stop)
                when {
                    obbt == null -> buildInfeasibleObbtBranch(bestCol)
                    obbt.isNotEmpty() -> tightenedBranch(node, obbt, bestCol)
                    else -> splitOpenRealColumn(node, bestCol, primal)
                }
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    private fun buildIntegerOperandSplitBranch(node: BnbNode, op: SpatialOpNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestSplit = 0L
        var bestWidth = -1.0
        for (arg in op.arguments) {
            if (graph.columns[arg].kind != BnbColumnKind.INTEGER) continue
            val b = nodeBoxes[arg]
            val p = primal.getOrElse(arg) { 0.0 }
            if (!b.isBounded) {
                val fl = openIntegerSplit(arg, b, p) ?: continue
                return integerSplitBranch(node, arg, fl + 0.5, fl, BnbBranchSource.ADAPTER)
            }
            val fl = boundedIntegerSplit(arg, b, p) ?: continue
            val w = b.width
            if (w >= 1.0 - config.integralityTolerance && w > bestWidth) {
                bestWidth = w
                bestCol = arg
                bestSplit = fl
            }
        }
        if (bestCol < 0) return null
        return integerSplitBranch(node, bestCol, bestSplit + 0.5, bestSplit, BnbBranchSource.ADAPTER)
    }

    private fun toIntegerBound(value: BigFraction, upper: Boolean, strict: Boolean): BigFraction {
        if (strict && value.isInteger) {
            return if (upper) value - BigFraction.ONE else value + BigFraction.ONE
        }
        val snapped = if (!value.isInteger && numericalMode) {
            val d = value.toDouble()
            if (d.isFinite() && abs(d) < MAX_EXACT_INTEGER_DOUBLE) {
                val rounded = if (upper) {
                    floor(d + config.integralityTolerance)
                } else {
                    ceil(d - config.integralityTolerance)
                }
                BigFraction.ofDouble(rounded)
            } else {
                null
            }
        } else {
            null
        }
        return snapped ?: if (upper) value.floor() else value.ceil()
    }

    @Suppress("CyclomaticComplexMethod")
    private fun exactIntegerBounds(col: Int): Pair<BigFraction?, BigFraction?> {
        val lpBounds = driver.solver.state.model.column(col).bounds
        val exBox = nodeExactBoxes[col]
        var lo: BigFraction? = null
        var hi: BigFraction? = null
        fun tightenLower(value: BigFraction, strict: Boolean = false) {
            val bound = toIntegerBound(value, upper = false, strict = strict)
            val prev = lo
            if (prev == null || bound > prev) lo = bound
        }
        fun tightenUpper(value: BigFraction, strict: Boolean = false) {
            val bound = toIntegerBound(value, upper = true, strict = strict)
            val prev = hi
            if (prev == null || bound < prev) hi = bound
        }
        exBox.lower?.let { tightenLower(it) }
        exBox.upper?.let { tightenUpper(it) }
        lpBounds.lower?.let { tightenLower(it.number.value, it.strict) }
        lpBounds.upper?.let { tightenUpper(it.number.value, it.strict) }
        if (numericalMode) {
            val box = nodeBoxes[col]
            if (box.lower.isFinite()) {
                BigFraction.ofDouble(ceil(box.lower - config.integralityTolerance))?.let { tightenLower(it) }
            }
            if (box.upper.isFinite()) {
                BigFraction.ofDouble(floor(box.upper + config.integralityTolerance))?.let { tightenUpper(it) }
            }
        }
        if (graph.columns[col].kind == BnbColumnKind.BOOLEAN) {
            val prevLo = lo
            if (prevLo == null || prevLo < BigFraction.ZERO) lo = BigFraction.ZERO
            val prevHi = hi
            if (prevHi == null || prevHi > BigFraction.ONE) hi = BigFraction.ONE
        }
        return lo to hi
    }

    private fun boundedIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        return boundedIntegerSplit(loExact, hiExact, box, primalValue)
    }

    @Suppress("ReturnCount")
    private fun boundedIntegerSplit(
        loExact: BigFraction?,
        hiExact: BigFraction?,
        box: RealBox,
        primalValue: Double,
    ): Long? {
        if (loExact != null && hiExact != null && loExact >= hiExact) return null
        val lo = loExact?.ceilLongOrNull()
        val hi = hiExact?.floorLongOrNull()
        if (lo != null && hi != null) {
            if (lo >= hi) return null
            val mid = (lo shr 1) + (hi shr 1) + (lo and hi and 1L)
            val raw = if (primalValue.isFinite() &&
                primalValue >= Long.MIN_VALUE.toDouble() &&
                primalValue < Long.MAX_VALUE.toDouble()
            ) {
                val candidate = floor(primalValue).toLong()
                if (candidate in lo until hi) candidate else mid
            } else {
                mid
            }
            return raw.coerceIn(lo, hi - 1L)
        }
        return integerSplit(box, primalValue)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, box.midpoint())?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
            ?: integerSplit(box, 0.0)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }
    }

    @Suppress("ReturnCount")
    private fun openIntegerSplit(col: Int, box: RealBox, primalValue: Double): Long? {
        val (loExact, hiExact) = exactIntegerBounds(col)
        if (loExact != null && hiExact != null) {
            return boundedIntegerSplit(loExact, hiExact, box, primalValue)
        }
        val pivot = chooseOpenSplitPoint(box, primalValue)
        if (pivot != null) {
            integerSplit(box, pivot)?.takeIf { fitsExactIntegerSplit(it, loExact, hiExact) }?.let { return it }
        }
        if (fitsExactIntegerSplit(0L, loExact, hiExact)) return 0L
        if (loExact != null && hiExact == null) {
            val loLong = loExact.ceilLongOrNull() ?: return null
            if (loLong < Long.MAX_VALUE) return loLong
        }
        if (hiExact != null && loExact == null) {
            val hiLong = hiExact.floorLongOrNull() ?: return null
            if (hiLong > Long.MIN_VALUE) return hiLong - 1L
        }
        return null
    }

    private fun fitsExactIntegerSplit(candidate: Long, loExact: BigFraction?, hiExact: BigFraction?): Boolean {
        if (candidate == Long.MAX_VALUE) return false
        val big = BigFraction.ofLong(candidate)
        return (loExact == null || big >= loExact) && (hiExact == null || big < hiExact)
    }

    private fun findAnySplittableNonlinearBranch(node: BnbNode, primal: DoubleArray): BnbBranch? =
        if (numericalMode) {
            findAnyNumericalNonlinearBranch(node, primal)
        } else {
            findAnyExactNonlinearBranch(node, primal)
        }

    private fun findAnyNumericalNonlinearBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestScore = -1.0
        val ps = pseudocosts
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            val box = nodeBoxes[col]
            if (!box.isBounded) {
                splitOpenRealColumn(node, col, primal)?.let { return it }
                continue
            }
            val w = box.width
            if (w.isFinite() && w <= config.minBoxWidth(box.lower, box.upper)) continue
            val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(col) { box.midpoint() }) ?: continue
            val score = if (ps != null) {
                val frac = boxFraction(box, pivot)
                ps.score(ps.estimatedDownGain(col, frac), ps.estimatedUpGain(col, frac)) * w
            } else {
                w
            }
            if (score > bestScore) {
                bestScore = score
                bestCol = col
            }
        }
        return if (bestCol >= 0) splitBoundedRealColumn(node, bestCol, primal) else null
    }

    private fun findAnyExactNonlinearBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        var bestCol = -1
        var bestWidth: BigFraction? = null
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            if (!nodeExactBoxes[col].isBounded) {
                splitOpenRealColumn(node, col, primal)?.let { return it }
                continue
            }
            val w = exactBoundedWidth(col) ?: continue
            if (bestWidth == null || w > bestWidth) {
                bestWidth = w
                bestCol = col
            }
        }
        return if (bestCol >= 0) splitBoundedRealColumn(node, bestCol, primal) else null
    }

    private fun splitBoundedRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? =
        if (numericalMode) {
            val box = nodeBoxes[col]
            chooseBoundedSplitPoint(box, primal.getOrElse(col) { box.midpoint() })
                ?.let { pivot -> buildRealSplitBranch(node, col, pivot, primal.getOrElse(col) { pivot }) }
        } else {
            splitBoundedExactRealColumn(node, col, primal)
        }

    private fun splitBoundedExactRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val exBox = nodeExactBoxes[col]
        val lo = exBox.lower
        val hi = exBox.upper
        if (lo == null || hi == null || lo >= hi) return null
        val mid = (lo + hi) * EXACT_HALF
        val midDouble = mid.toDouble()
        return buildExactRealSplitBranch(
            node, col, mid, preferLeft = primal.getOrElse(col) { midDouble } <= midDouble,
        )
    }

    private fun splitOpenRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val lpValue = primal.getOrElse(col) { 0.0 }
        if (numericalMode) {
            return chooseOpenSplitPoint(nodeBoxes[col], lpValue)?.let { buildRealSplitBranch(node, col, it, lpValue) }
        }
        val exBox = nodeExactBoxes[col]
        val candidate = chooseOpenSplitPoint(nodeBoxes[col], lpValue)
            ?.let { BigFraction.ofDouble(it) }
            ?.takeIf { (exBox.lower == null || it > exBox.lower) && (exBox.upper == null || it < exBox.upper) }
            ?: chooseExactOpenSplitPoint(exBox)
        return candidate?.let { buildExactRealSplitBranch(node, col, it, preferLeft = lpValue <= it.toDouble()) }
    }

    private fun chooseExactOpenSplitPoint(box: ExactBox): BigFraction? {
        val lo = box.lower
        val hi = box.upper
        return when {
            lo == null && hi == null -> BigFraction.ZERO
            lo == null && hi != null -> if (hi.signum() > 0) {
                BigFraction.ZERO
            } else {
                val neg = hi.negated()
                hi - if (neg > BigFraction.ONE) neg else BigFraction.ONE
            }
            lo != null && hi == null -> if (lo.signum() < 0) {
                BigFraction.ZERO
            } else {
                lo + if (lo > BigFraction.ONE) lo else BigFraction.ONE
            }
            else -> null
        }
    }

    private fun boxFraction(box: RealBox, pivot: Double): Double {
        if (!box.isBounded || !pivot.isFinite()) return 0.5
        val w = box.width
        val raw = if (w.isFinite()) {
            if (w > 0.0) (pivot - box.lower) / w else Double.NaN
        } else {
            val halfW = box.upper * 0.5 - box.lower * 0.5
            if (halfW.isFinite() && halfW > 0.0) (pivot * 0.5 - box.lower * 0.5) / halfW else Double.NaN
        }
        return if (raw.isFinite()) raw.coerceIn(0.1, 0.9) else 0.5
    }

    @Suppress("ReturnCount")
    private fun chooseBoundedSplitPoint(box: RealBox, lpPoint: Double): Double? {
        if (!box.isBounded) return null
        val lo = box.lower
        val hi = box.upper
        val w = hi - lo
        if (w.isFinite() && w <= config.minBoxWidth(lo, hi)) return null
        val mid = box.midpoint()
        val split = if (lpPoint.isFinite() && lpPoint > lo && lpPoint < hi) {
            val margin = if (w.isFinite()) 0.15 * w else 0.30 * (hi * 0.5 - lo * 0.5)
            val clamped = lpPoint.coerceIn(lo + margin, hi - margin)
            0.5 * mid + 0.5 * clamped
        } else {
            mid
        }
        val safe = if (split.isFinite() && split > lo && split < hi) split else mid
        return if (safe.isFinite() && safe > lo && safe < hi) safe else null
    }

    private fun chooseOpenSplitPoint(box: RealBox, lpPoint: Double): Double? {
        val lo = box.lower
        val hi = box.upper
        val loMargin = if (lo.isFinite()) {
            maxOf(SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN, SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * abs(lo))
        } else {
            0.0
        }
        val hiMargin = if (hi.isFinite()) {
            maxOf(SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN, SPATIAL_OPEN_SPLIT_INTERIOR_MARGIN * abs(hi))
        } else {
            0.0
        }
        val lpInterior = lpPoint.isFinite() &&
            (!lo.isFinite() || lpPoint >= lo + loMargin) &&
            (!hi.isFinite() || lpPoint <= hi - hiMargin)
        val near = lpPoint.coerceIn(-SPATIAL_OPEN_SPLIT_MAX_PIVOT, SPATIAL_OPEN_SPLIT_MAX_PIVOT)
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
        val exactPivot = BigFraction.ofDouble(pivot) ?: return null
        return buildExactRealSplitBranch(node, column, exactPivot, preferLeft = lpValue <= pivot)
    }

    private fun buildExactRealSplitBranch(
        node: BnbNode,
        column: Int,
        exactPivot: BigFraction,
        preferLeft: Boolean,
    ): BnbBranch {
        val boundNum = ExactLpNumber.of(exactPivot)
        val box = nodeBoxes[column]
        val pivotDouble = exactPivot.toDouble()
        val fraction = boxFraction(box, pivotDouble)
        val ps = pseudocosts
        val baseBound = node.dualBound
        val downEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedDownGain(column, fraction)
        } else {
            Double.NaN
        }
        val upEst = if (ps != null && baseBound.isFinite()) {
            baseBound + ps.estimatedUpGain(column, fraction)
        } else {
            Double.NaN
        }
        fun child(upper: Boolean) = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper, boundNum)),
            adapterState = node.adapterState,
            preferred = upper == preferLeft,
            branchColumn = column,
            branchUpper = upper,
            branchFraction = fraction,
            estimatedBound = if (upper) downEst else upEst,
            dualBoundCap = node.dualBoundCap,
        )
        spatialSplits++
        return BnbBranch(
            children = listOf(child(upper = true), child(upper = false)),
            source = BnbBranchSource.ADAPTER,
            column = column,
        )
    }

    private fun popSyncedStateAbove(lcaDepth: Int) {
        while (boxUndoDepths.size > 0 && boxUndoDepths[boxUndoDepths.size - 1] > lcaDepth) {
            val last = boxUndoDepths.size - 1
            boxUndoDepths.removeAtSwap(last)
            val col = boxUndoCols[last]
            boxUndoCols.removeAtSwap(last)
            syncedBoxes[col] = boxUndoPrevBoxes.removeAt(last)
        }
        while (exactBoxUndoDepths.size > 0 && exactBoxUndoDepths[exactBoxUndoDepths.size - 1] > lcaDepth) {
            val last = exactBoxUndoDepths.size - 1
            exactBoxUndoDepths.removeAtSwap(last)
            val col = exactBoxUndoCols[last]
            exactBoxUndoCols.removeAtSwap(last)
            syncedExactBoxes[col] = exactBoxUndoPrevBoxes.removeAt(last)
        }
        while (emittedGuardedDepths.size > 0 && emittedGuardedDepths[emittedGuardedDepths.size - 1] > lcaDepth) {
            val last = emittedGuardedDepths.size - 1
            emittedGuardedDepths.removeAtSwap(last)
            val gIdx = emittedGuardedList[last]
            emittedGuardedList.removeAtSwap(last)
            emittedGuardedFlags[gIdx] = false
        }
        while (capUndoDepths.size > 0 && capUndoDepths[capUndoDepths.size - 1] > lcaDepth) {
            val last = capUndoDepths.size - 1
            capUndoDepths.removeAtSwap(last)
            syncedDualBoundCap = capUndoPrevCaps.removeAt(last)
        }
    }

    private fun recordSyncedDualBoundCap(depth: Int, cap: Double) {
        if (!cap.isFinite() || cap >= syncedDualBoundCap) return
        if (depth > 0) {
            capUndoDepths.add(depth)
            capUndoPrevCaps.add(syncedDualBoundCap)
        }
        syncedDualBoundCap = cap
    }

    private fun commitSyncedState(
        depth: Int,
        refreshedCols: IntArrayList,
        newlyActiveGuardedIndices: IntArrayList,
    ) {
        if (!emittedRootEstimators) {
            emittedRootEstimators = true
            for (c in 0 until graph.numColumns) {
                syncedBoxes[c] = nodeBoxes[c]
                syncedExactBoxes[c] = nodeExactBoxes[c]
            }
        } else {
            for (k in 0 until refreshedCols.size) {
                val c = refreshedCols[k]
                if (numericalMode) {
                    if (depth > 0) {
                        boxUndoDepths.add(depth)
                        boxUndoCols.add(c)
                        boxUndoPrevBoxes.add(syncedBoxes[c])
                    }
                    syncedBoxes[c] = nodeBoxes[c]
                } else {
                    if (depth > 0) {
                        exactBoxUndoDepths.add(depth)
                        exactBoxUndoCols.add(c)
                        exactBoxUndoPrevBoxes.add(syncedExactBoxes[c])
                    }
                    syncedExactBoxes[c] = nodeExactBoxes[c]
                    syncedBoxes[c] = nodeBoxes[c]
                }
            }
        }
        for (k in 0 until newlyActiveGuardedIndices.size) {
            val gIdx = newlyActiveGuardedIndices[k]
            emittedGuardedFlags[gIdx] = true
            if (depth > 0) {
                emittedGuardedList.add(gIdx)
                emittedGuardedDepths.add(depth)
            }
        }
    }

    private fun shouldRefreshNumericalBox(old: RealBox, next: RealBox, minShrink: Double): Boolean {
        if (old == next) return false
        if (next.isEmpty) return true
        if (!old.isBounded && next.isBounded) return true
        if ((!old.lower.isFinite() && next.lower.isFinite()) || (!old.upper.isFinite() && next.upper.isFinite())) {
            return true
        }
        if (!old.isPoint && next.isPoint) return true
        if ((old.lower < 0.0 && next.lower >= 0.0) || (old.upper > 0.0 && next.upper <= 0.0)) return true
        if (old.isBounded && next.isBounded) {
            val oldW = old.width
            val nextW = next.width
            if (!oldW.isFinite() || oldW <= 0.0) return true
            return nextW <= (1.0 - minShrink) * oldW
        }
        val loShift = if (old.lower.isFinite() && next.lower.isFinite() && next.lower > old.lower) {
            next.lower - old.lower > minShrink * maxOf(1.0, abs(old.lower))
        } else {
            false
        }
        val hiShift = if (old.upper.isFinite() && next.upper.isFinite() && next.upper < old.upper) {
            old.upper - next.upper > minShrink * maxOf(1.0, abs(old.upper))
        } else {
            false
        }
        return loShift || hiShift
    }

    private fun collectRefreshedEstimatorColumns(): IntArrayList {
        val cols = IntArrayList()
        if (!emittedRootEstimators || graph.ops.isEmpty()) return cols
        val minShrink = config.tuning.spatialEstimatorRefreshMinShrink
        for (c in 0 until graph.numColumns) {
            if (graph.opsByColumn[c].isEmpty()) continue
            val changed = if (numericalMode) {
                shouldRefreshNumericalBox(syncedBoxes[c], nodeBoxes[c], minShrink)
            } else {
                nodeExactBoxes[c] != syncedExactBoxes[c]
            }
            if (changed) cols.add(c)
        }
        return cols
    }

    private fun collectNewlyActiveGuardedIndices(): IntArrayList {
        val newlyActive = IntArrayList()
        if (graph.guardedRows.isEmpty()) return newlyActive
        for (gIdx in graph.guardedRows.indices) {
            if (emittedGuardedFlags[gIdx]) continue
            val g = graph.guardedRows[gIdx]
            val box = nodeBoxes[g.activatorColumn]
            if ((g.activeWhenTrue && box.lower >= 0.5) || (!g.activeWhenTrue && box.upper <= 0.5)) {
                newlyActive.add(gIdx)
            }
        }
        return newlyActive
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun buildIncrementalEstimatorRows(
        refreshedCols: IntArrayList,
        stop: ExecutionControl,
        deferUnfixed: Boolean = false,
    ): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        if (!emittedRootEstimators) return buildNodeEstimatorRows(null, stop)
        if (refreshedCols.isEmpty()) return emptyList()
        val mark = opRefreshScratch
        var markedAny = false
        for (k in 0 until refreshedCols.size) {
            val col = refreshedCols[k]
            for (opIdx in graph.opsByColumn[col]) {
                if (mark[opIdx]) continue
                val op = graph.ops[opIdx]
                // Only operand boxes affect estimators (Quotient also depends on its result box).
                if (op.operator == NonlinearOperator.Quotient || col != op.result || col in op.arguments) {
                    mark[opIdx] = true
                    markedAny = true
                }
            }
        }
        if (!markedAny) return emptyList()
        return try {
            buildNodeEstimatorRows(mark, stop, deferUnfixed = deferUnfixed)
        } finally {
            for (k in 0 until refreshedCols.size) {
                for (opIdx in graph.opsByColumn[refreshedCols[k]]) mark[opIdx] = false
            }
        }
    }

    @Suppress("CyclomaticComplexMethod", "NestedBlockDepth")
    private fun buildNodeEstimatorRows(
        opMask: BooleanArray?,
        stop: ExecutionControl,
        deferUnfixed: Boolean = false,
    ): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        val rows = ArrayList<BnbLocalRow>()
        val isRoot = !emittedRootEstimators
        if (numericalMode) {
            val monotonicity = operatorMonotonicity
            for (op in graph.ops) {
                if (stop()) break
                if (opMask != null && !opMask[op.id]) continue
                if (deferUnfixed && opMask != null) {
                    val hasNonZeroPointArg = op.operator == NonlinearOperator.Product &&
                        ((nodeBoxes[op.arguments[0]].isPoint && nodeBoxes[op.arguments[0]].lower != 0.0) ||
                            (nodeBoxes[op.arguments[1]].isPoint && nodeBoxes[op.arguments[1]].lower != 0.0))
                    if (!hasNonZeroPointArg) continue
                }
                if (useLazyMcCormick && op.operator == NonlinearOperator.Product) {
                    val left = nodeBoxes[op.arguments[0]]
                    val right = nodeBoxes[op.arguments[1]]
                    if (!left.isPoint && !right.isPoint) continue
                }
                val need = if (op.operator == NonlinearOperator.Quotient) {
                    EstimatorNeed.BOTH
                } else {
                    monotonicity[op.id]
                }
                for (cut in numericalEstimators(op, anchor = null, stop)) {
                    if (!cutMatchesNeed(need, cut)) continue
                    numericalCutToLocalRow(op, cut, globalCut = isRoot, permanent = false)?.let(rows::add)
                }
            }
        } else {
            val arith = requireNotNull(exactArithmetic)
            for (op in graph.ops) {
                if (stop()) break
                if (opMask != null && !opMask[op.id]) continue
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
                for (cut in exactEstimators(op, argBoxes, anchor = null, arith)) {
                    exactCutToLocalRow(op, cut)?.let {
                        rows.add(it)
                        initialEstimatorCutsAdded++
                    }
                }
            }
        }
        return rows
    }

    private fun isUnconditionallyGlobalConvexCut(
        op: SpatialOpNode,
        cut: NumericalLinearCut,
    ): Boolean = when (op.operator) {
        NonlinearOperator.Square,
        is NonlinearOperator.EuclideanNorm,
        NonlinearOperator.Abs,
        is NonlinearOperator.Maximum,
        -> cut.resultCoeff < 0.0
        is NonlinearOperator.Minimum -> cut.resultCoeff > 0.0
        else -> false
    }

    private fun isRootBoxGlobalConvexCut(
        op: SpatialOpNode,
        cut: NumericalLinearCut,
    ): Boolean = when (val kind = op.operator) {
        NonlinearOperator.Exp,
        is NonlinearOperator.ExpBase,
        NonlinearOperator.Cosh,
        -> cut.resultCoeff < 0.0
        NonlinearOperator.Log,
        is NonlinearOperator.LogBase,
        NonlinearOperator.Sqrt,
        -> cut.resultCoeff > 0.0
        is NonlinearOperator.IntPower -> kind.exponent >= 2 && (kind.exponent and 1) == 0 && cut.resultCoeff < 0.0
        else -> false
    }

    private fun isWellSpacedGlobalAnchor(opId: Int, argCol: Int, anchorVal: Double): Boolean {
        val prev = opGlobalTangentAnchors[opId] ?: return true
        val rootBox = rootBoxes[argCol]
        val scale = if (rootBox.isBounded && rootBox.width.isFinite() && rootBox.width > 0.0) {
            rootBox.width
        } else {
            maxOf(1.0, abs(anchorVal))
        }
        val minGap = SPATIAL_GLOBAL_TANGENT_MIN_ANCHOR_GAP * scale
        for (i in prev.indices) {
            if (abs(anchorVal - prev[i]) < minGap) return false
        }
        return true
    }

    private fun recordGlobalAnchor(opId: Int, anchorVal: Double) {
        val list = opGlobalTangentAnchors[opId] ?: ArrayList<Double>(4).also { opGlobalTangentAnchors[opId] = it }
        list.add(anchorVal)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun separateViolatedTangents(
        nodeDepth: Int,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>()
        val tol = if (numericalMode) spatialTangentViolationTolerance(config.feasibilityTolerance) else 0.0
        if (numericalMode) {
            val monotonicity = operatorMonotonicity
            val maxGlobal = config.tuning.spatialMaxGlobalTangents.toLong()
            val maxGlobalPerOp = config.tuning.spatialMaxGlobalTangentsPerOp
            val isRoot = nodeDepth == 0
            for (op in graph.ops) {
                if (stop()) break
                if (useLazyMcCormick && op.operator == NonlinearOperator.Product) continue
                val need = if (op.operator == NonlinearOperator.Quotient) {
                    EstimatorNeed.BOTH
                } else {
                    monotonicity[op.id]
                }
                val anchor = DoubleArray(op.arguments.size) { primal[op.arguments[it]] }
                val yVal = primal[op.result]
                val zeroOpSlack = !hasOperatorResidualSlack || !op.readsSlack
                var rootPromotedForOp = false
                for (cut in numericalEstimators(op, anchor, stop)) {
                    if (!cutMatchesNeed(need, cut)) continue
                    val viol = cut.violation(anchor, yVal)
                    if (!viol.isFinite() || viol <= tol * maxOf(1.0, abs(cut.rhs))) continue
                    val isUncondConvex = isUnconditionallyGlobalConvexCut(op, cut)
                    val isRootBoxConvex = !isUncondConvex && op.arguments.size == 1 &&
                        isRootBoxGlobalConvexCut(op, cut)
                    // Depth-0 cuts already survive the entire search without entering permanentRows.
                    if (isRoot && zeroOpSlack && (isUncondConvex || isRootBoxConvex)) {
                        numericalCutToLocalRow(op, cut, globalCut = true, permanent = false)?.let {
                            rows.add(it)
                            if (op.arguments.size == 1) recordGlobalAnchor(op.id, anchor[0])
                        }
                        continue
                    }
                    val canPromote = !isRoot && zeroOpSlack &&
                        globalTangentsAdded < maxGlobal &&
                        opGlobalTangentsAdded[op.id] < maxGlobalPerOp
                    if (canPromote && isUncondConvex) {
                        val spaced = op.arguments.size != 1 ||
                            isWellSpacedGlobalAnchor(op.id, op.arguments[0], anchor[0])
                        if (spaced) {
                            numericalCutToLocalRow(op, cut, globalCut = true, permanent = true)?.let {
                                rows.add(it)
                                globalTangentsAdded++
                                opGlobalTangentsAdded[op.id]++
                                if (op.arguments.size == 1) recordGlobalAnchor(op.id, anchor[0])
                            }
                            continue
                        }
                    }
                    if (canPromote && isRootBoxConvex) {
                        val argCol = op.arguments[0]
                        if (isWellSpacedGlobalAnchor(op.id, argCol, anchor[0])) {
                            val rootArgBox = rootBoxes[argCol]
                            if (nodeBoxes[argCol] == rootArgBox) {
                                numericalCutToLocalRow(op, cut, globalCut = true, permanent = true)?.let {
                                    rows.add(it)
                                    globalTangentsAdded++
                                    opGlobalTangentsAdded[op.id]++
                                    recordGlobalAnchor(op.id, anchor[0])
                                }
                                continue
                            }
                            if (!rootPromotedForOp && rootArgBox.isBounded) {
                                rootPromotedForOp = true
                                val rootCuts = NonlinearFunctionTable.estimatorsNumerical(
                                    op = op.operator,
                                    args = listOf(rootArgBox),
                                    image = rootBoxes[op.result],
                                    anchor = anchor,
                                ) { stop.charge(1L) }
                                var bestRoot: NumericalLinearCut? = null
                                var bestRootViol = 0.0
                                for (rc in rootCuts) {
                                    if (!cutMatchesNeed(need, rc) || !isRootBoxGlobalConvexCut(op, rc)) continue
                                    val rv = rc.violation(anchor, yVal)
                                    if (rv.isFinite() && rv > tol * maxOf(1.0, abs(rc.rhs)) && rv > bestRootViol) {
                                        bestRootViol = rv
                                        bestRoot = rc
                                    }
                                }
                                if (bestRoot != null) {
                                    numericalCutToLocalRow(op, bestRoot, globalCut = true, permanent = true)?.let {
                                        rows.add(it)
                                        globalTangentsAdded++
                                        opGlobalTangentsAdded[op.id]++
                                        recordGlobalAnchor(op.id, anchor[0])
                                    }
                                    continue
                                }
                            }
                        }
                    }
                    numericalCutToLocalRow(op, cut)?.let(rows::add)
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
                for (cut in exactEstimators(op, argBoxes, anchor, arith)) {
                    if (cut.residual(rawAnchor, yVal).signum() > 0) {
                        exactCutToLocalRow(op, cut)?.let(rows::add)
                    }
                }
            }
        }
        return rows
    }

    private fun numericalEstimators(op: SpatialOpNode, anchor: DoubleArray?, stop: ExecutionControl) =
        NonlinearFunctionTable.estimatorsNumerical(
            op = op.operator,
            args = List(op.arguments.size) { nodeBoxes[op.arguments[it]] },
            image = nodeBoxes[op.result],
            anchor = anchor,
        ) { stop.charge(1L) }

    // Empty when the operator needs more arithmetic than its limits allow.
    private fun exactEstimators(
        op: SpatialOpNode,
        argBoxes: List<ExactBox>,
        anchor: List<BigFraction>?,
        arithmetic: TranscendentalArithmetic,
    ): List<ExactLinearCut> = try {
        NonlinearFunctionTable.estimatorsExact(
            op = op.operator,
            args = argBoxes,
            image = nodeExactBoxes[op.result],
            anchor = anchor,
            arithmetic = arithmetic,
            terms = config.exactTerms,
        )
    } catch (_: com.eignex.klause.arithmetic.transcendental.TranscendentalResourceLimit) {
        emptyList()
    }

    private fun separateQuadraticCutRows(
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        bqpSeen: MutableSet<String>?,
        rltSeen: MutableSet<String>?,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>(maxCuts)
        quadraticCuts.separate(
            primal = primal,
            boxes = nodeBoxes,
            exactBoxes = nodeExactBoxes,
            numericalMode = numericalMode,
            feasibilityTolerance = solveContext.feasibilityTolerance,
            maxLpBits = maxLpBits,
            maxCuts = maxCuts,
            workLimit = workLimit,
            stop = stop,
            tuning = config.cutTuning,
            bqpSeenKeys = bqpSeen,
            rltSeenKeys = rltSeen,
            onBqpCut = { cut -> bqpCutToLocalRow(cut)?.let(rows::add) },
            onRltCut = { cut -> rltCutToLocalRow(cut, globalCut)?.let(rows::add) },
        )
        return rows
    }

    private fun bqpCutToLocalRow(cut: BqpCut): BnbLocalRow? {
        if (cut.columns.isEmpty()) return null
        val terms = List(cut.columns.size) { i -> cut.columns[i] to ExactLpNumber.of(cut.coefficients[i]) }
        val slack = ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict = false))
        val lpRow = LpScopedRow(
            nextLocalRowId++,
            terms,
            ExactLpNumber.of(cut.rhs),
            ExactLpColumn(slack, integral = false),
            ExactLpRow(global = true, strict = false),
        )
        val perm = globalTangentsAdded < config.tuning.spatialMaxGlobalTangents.toLong()
        if (perm) globalTangentsAdded++
        return BnbLocalRow(lpRow, origin = null, permanent = perm)
    }

    private fun rltCutToLocalRow(cut: RltCut, globalCut: Boolean): BnbLocalRow? {
        if (cut.columns.isEmpty()) return null
        val exactCoeffs = cut.exactCoefficients
        val exactRhs = cut.exactRhs
        val terms: List<Pair<Int, ExactLpNumber>>
        val rhsNum: ExactLpNumber
        if (exactCoeffs != null && exactRhs != null) {
            if (!exactRhs.fitsSpatialLp()) return null
            terms = ArrayList(cut.columns.size)
            for (i in cut.columns.indices) {
                val v = exactCoeffs[i]
                if (!v.fitsSpatialLp()) return null
                terms.add(cut.columns[i] to ExactLpNumber.of(v))
            }
            rhsNum = ExactLpNumber.of(exactRhs)
        } else {
            val rhsBf = BigFraction.ofDouble(cut.rhs) ?: return null
            if (!rhsBf.fitsSpatialLp()) return null
            terms = ArrayList(cut.columns.size)
            for (i in cut.columns.indices) {
                val bf = BigFraction.ofDouble(cut.coefficients[i]) ?: return null
                if (!bf.fitsSpatialLp()) return null
                terms.add(cut.columns[i] to ExactLpNumber.of(bf))
            }
            rhsNum = ExactLpNumber.of(rhsBf)
        }
        val slack = ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict = false))
        val lpRow = LpScopedRow(
            nextLocalRowId++,
            terms,
            rhsNum,
            ExactLpColumn(slack, integral = false),
            ExactLpRow(global = globalCut, strict = false),
        )
        return BnbLocalRow(lpRow, origin = rltCutOriginSlack(cut, nodeBoxes))
    }

    private fun cutMatchesNeed(need: EstimatorNeed, cut: NumericalLinearCut): Boolean = when (need) {
        EstimatorNeed.BOTH -> true
        EstimatorNeed.UNDER_ONLY -> cut.resultCoeff < 0.0
        EstimatorNeed.OVER_ONLY -> cut.resultCoeff > 0.0
    }

    private class LazyMcCormickCandidate(
        val op: SpatialOpNode,
        val cut: NumericalLinearCut,
        val efficacy: Double,
    )

    @Suppress("NestedBlockDepth")
    private fun separateViolatedMcCormickRows(
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        if (maxCuts <= 0 || stop()) return emptyList()
        val tol = spatialTangentViolationTolerance(config.feasibilityTolerance)
        val monotonicity = operatorMonotonicity
        val candidates = ArrayList<LazyMcCormickCandidate>()
        val anchor = DoubleArray(2)
        for (op in graph.ops) {
            if (stop()) break
            if (op.operator != NonlinearOperator.Product) continue
            val left = nodeBoxes[op.arguments[0]]
            val right = nodeBoxes[op.arguments[1]]
            if (left.isPoint || right.isPoint) continue
            anchor[0] = primal[op.arguments[0]]
            anchor[1] = primal[op.arguments[1]]
            val yVal = primal[op.result]
            val need = monotonicity[op.id]
            for (cut in numericalEstimators(op, anchor = null, stop)) {
                if (!cutMatchesNeed(need, cut)) continue
                val viol = cut.violation(anchor, yVal)
                if (!viol.isFinite() || viol <= tol * maxOf(1.0, abs(cut.rhs))) continue
                var normSq = cut.resultCoeff * cut.resultCoeff
                for (c in cut.argCoeffs) normSq += c * c
                val norm = sqrt(normSq)
                if (norm <= 0.0 || !norm.isFinite()) continue
                candidates.add(LazyMcCormickCandidate(op, cut, viol / norm))
            }
        }
        if (candidates.isEmpty()) return emptyList()
        candidates.sortByDescending { it.efficacy }
        val rows = ArrayList<BnbLocalRow>(minOf(maxCuts, candidates.size))
        for (cand in candidates) {
            if (rows.size >= maxCuts || stop()) break
            numericalCutToLocalRow(cand.op, cand.cut, globalCut = globalCut)?.let(rows::add)
        }
        return rows
    }

    private fun numericalCutToLocalRow(
        op: SpatialOpNode,
        cut: NumericalLinearCut,
        globalCut: Boolean = false,
        permanent: Boolean = false,
    ): BnbLocalRow? {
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
        val row = scopedRow(terms, rhsBf, cut.strict, global = globalCut)
        val delta = cutRelaxationDelta(op, cut)
        val origin: Any? = if (delta == null) {
            Double.POSITIVE_INFINITY
        } else if (delta > 0.0) {
            delta
        } else {
            null
        }
        val isPerm = permanent && globalCut && origin == null
        return BnbLocalRow(row, origin, permanent = isPerm)
    }

    private fun separateMipRootCutRows(
        res: BnbNodeLpResult.Optimal,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        if (maxCuts <= 0 || stop()) return emptyList()
        val cuts = ModelCutSeparator.separate(
            exactModel = driver.solver.state.model,
            lpModel = driver.solver.state.ownerWorkingModel(),
            basis = res.basis,
            primal = res.primal,
            numericalMode = numericalMode,
            globalBoundsOnly = true,
            maxCuts = maxCuts,
            workLimit = workLimit,
            stop = stop,
            feasibilityTolerance = solveContext.feasibilityTolerance,
            tuning = config.cutTuning,
        )
        if (cuts.isEmpty()) return emptyList()
        return List(cuts.size) { i ->
            val cut = cuts[i]
            BnbLocalRow(cut.toScopedRow(nextLocalRowId++), origin = null, permanent = cut.global)
        }
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun runRootBoundedObbt(
        node: BnbNode,
        current: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val maxCols = config.tuning.spatialBoundedObbtMaxColumns
        if (maxCols <= 0 || stop()) return current
        val candidates = ArrayList<Int>()
        for (c in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[c]) continue
            val box = nodeBoxes[c]
            if (!box.isBounded || box.isPoint) continue
            if (box.width <= config.minBoxWidth(box.lower, box.upper)) continue
            candidates.add(c)
        }
        if (candidates.isEmpty()) return current
        candidates.sortWith { a, b ->
            val opCmp = graph.opsByColumn[b].size.compareTo(graph.opsByColumn[a].size)
            if (opCmp != 0) opCmp else nodeBoxes[b].width.compareTo(nodeBoxes[a].width)
        }
        val limit = minOf(maxCols, candidates.size)
        val selected = IntArray(limit) { candidates[it] }
        val changes = runFloatObbtBatch(
            columns = selected,
            includeBounded = true,
            stop = stop,
            maxTotalPivots = config.tuning.spatialBoundedObbtMaxTotalPivots,
            maxStallColumns = config.tuning.spatialBoundedObbtMaxStallColumns,
        )
            ?: return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
        if (changes.isEmpty() || stop()) return current

        val cp = session
        if (cp != null) {
            when (applyBoundsToCp(cp, changes)) {
                true -> Unit
                false -> return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
                null -> return cancelledNodeLp(0)
            }
        }
        when (driver.applyNodeEdits(changes, emptyList(), stop)) {
            false -> return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
            null -> return BnbNodeLpResult.Indeterminate(
                reason = if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                iterations = 0,
            )
            true -> Unit
        }
        for (change in changes) {
            val c = change.column
            val v = change.bound.approximation
            val old = nodeBoxes[c]
            nodeBoxes[c] = if (change.upper) {
                RealBox(old.lower, minOf(old.upper, v))
            } else {
                RealBox(maxOf(old.lower, v), old.upper)
            }
        }

        // Propagate OBBT tightenings through FBBT and refresh estimators for tightened nonlinear operands.
        val fbbt = SpatialPropagator.propagateNumerical(
            graph = graph,
            boxes = nodeBoxes,
            integralityTol = config.integralityTolerance,
            operatorAbsTol = config.operatorResidualAbsTol,
            operatorRelTol = config.operatorResidualRelTol,
            stop = stop,
            tuning = config.tuning,
        )
        if (stop()) return cancelledNodeLp(0)
        if (fbbt is SpatialPropagationResult.Conflict) {
            fbbtConflicts++
            lastConflictColumn = fbbt.column
            return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
        }
        val extraBounds = collectTightenedBounds(cp)
        if (cp != null && extraBounds.isNotEmpty()) {
            when (applyBoundsToCp(cp, extraBounds)) {
                true -> Unit
                false -> return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
                null -> return cancelledNodeLp(0)
            }
        }
        if (extraBounds.isNotEmpty()) {
            when (driver.applyNodeEdits(extraBounds, emptyList(), stop)) {
                false -> return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
                null -> return BnbNodeLpResult.Indeterminate(
                    reason = if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                    iterations = 0,
                )
                true -> Unit
            }
        }
        val newlyActiveGuardedIndices = collectNewlyActiveGuardedIndices()
        val newlyActiveGuarded = if (newlyActiveGuardedIndices.isEmpty()) {
            emptyList()
        } else {
            List(newlyActiveGuardedIndices.size) { graph.guardedRows[newlyActiveGuardedIndices[it]].row }
        }
        val refreshedCols = collectRefreshedEstimatorColumns()
        val opRows = buildIncrementalEstimatorRows(refreshedCols, stop)
        val guardedLocalRows = buildActiveGuardedLocalRows(newlyActiveGuarded)
        val estimatorRows = when {
            opRows.isEmpty() -> guardedLocalRows
            guardedLocalRows.isEmpty() -> opRows
            else -> opRows + guardedLocalRows
        }
        if (stop()) return cancelledNodeLp(0)
        if (estimatorRows.isNotEmpty()) {
            when (driver.applyNodeEdits(emptyList(), estimatorRows, stop)) {
                false -> return BnbNodeLpResult.Infeasible(exactCertified = false, iterations = 0)
                null -> return BnbNodeLpResult.Indeterminate(
                    reason = if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                    iterations = 0,
                )
                true -> Unit
            }
        }
        commitSyncedState(driver.solver.state.depth, refreshedCols, newlyActiveGuardedIndices)
        for (c in 0 until graph.numColumns) rootBoxes[c] = nodeBoxes[c]
        if (cp != null) cpTrail?.retainPins()
        return solveNodeLp(node, warm = null, stop = stop)
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    private fun runFloatObbtBatch(
        columns: IntArray,
        includeBounded: Boolean,
        stop: ExecutionControl,
        maxTotalPivots: Int = 0,
        maxStallColumns: Int = 0,
    ): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>(columns.size * 2)
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val allowance = LpFloatAllowance(
            work = 0L,
            iterations = config.obbtIterationLimit,
            restarts = config.tuning.spatialNodeLpMaxRestarts,
        )
        val rowSlack = if (hasAnyToleranceSlack) currentRowSlack() else null
        val minImp = config.tuning.spatialMinImprovement
        var totalPivots = 0

        fun probeDirection(col: Int, maximize: Boolean): Pair<Boolean, Double?> {
            if (maxTotalPivots > 0 && totalPivots >= maxTotalPivots) return false to null
            val sign = if (maximize) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
            val costs = List(numVars) { if (it == col) sign else zero }
            val probeObj = ExactLpObjective(costs = costs, sense = Sense.MINIMIZE)
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            val attempt = solver.solveFloat(warm = null, token = stop, allowance = allowance)
            totalPivots += solver.lastMetrics.pivots
            val term = solver.lastFloatTermination
            if (term == LpFloatTermination.INFEASIBLE_CANDIDATE) return floatRayRefutesWithinTolerance(stop) to null
            if (term == LpFloatTermination.OPTIMAL_CANDIDATE) {
                val res = attempt?.second
                val wm = solver.state.ownerWorkingModel()
                if (res != null && wm != null) {
                    val cert = FloatDeductionCertificate.of(
                        wm, res.duals, null, feasibilityTolerance = solveContext.feasibilityTolerance,
                    )
                    if (cert != null) {
                        val bound = obbtRelaxedDualBound(wm, cert, rowSlack)
                        if (bound != null && bound.isFinite()) {
                            val widened = if (maximize) {
                                val v = -bound
                                if (abs(v) < SPATIAL_OBBT_ZERO_WIDENING) SPATIAL_OBBT_ZERO_WIDENING else v.nextUp()
                            } else {
                                if (abs(bound) < SPATIAL_OBBT_ZERO_WIDENING) {
                                    -SPATIAL_OBBT_ZERO_WIDENING
                                } else {
                                    bound.nextDown()
                                }
                            }
                            return false to widened
                        }
                    }
                }
            }
            return false to null
        }

        try {
            var stalledColumns = 0
            for (col in columns) {
                if (stop()) break
                if (maxTotalPivots > 0 && totalPivots >= maxTotalPivots) break
                if (maxStallColumns > 0 && stalledColumns >= maxStallColumns) break
                val box = nodeBoxes[col]
                val probeLo = !box.lower.isFinite() || (includeBounded && !box.isPoint)
                val probeHi = !box.upper.isFinite() || (includeBounded && !box.isPoint)
                val beforeCount = changes.size
                if (probeLo) {
                    val (inf, bound) = probeDirection(col, maximize = false)
                    if (inf) return null
                    if (bound != null && bound.isFinite() && bound > box.lower && abs(bound) <= maxFbbtLpBound) {
                        if (bound > box.upper) return null
                        if (!box.lower.isFinite() ||
                            shouldRefreshNumericalBox(box, RealBox(bound, box.upper), minImp)
                        ) {
                            BigFraction.ofDouble(bound)?.takeIf { it.fitsSpatialLp() }?.let {
                                changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(it)))
                            }
                        }
                    }
                }
                if (probeHi && !stop() && (maxTotalPivots <= 0 || totalPivots < maxTotalPivots)) {
                    val (inf, bound) = probeDirection(col, maximize = true)
                    if (inf) return null
                    if (bound != null && bound.isFinite() && bound < box.upper && abs(bound) <= maxFbbtLpBound) {
                        if (bound < box.lower) return null
                        if (!box.upper.isFinite() ||
                            shouldRefreshNumericalBox(box, RealBox(box.lower, bound), minImp)
                        ) {
                            BigFraction.ofDouble(bound)?.takeIf { it.fitsSpatialLp() }?.let {
                                changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(it)))
                            }
                        }
                    }
                }
                if (changes.size > beforeCount) stalledColumns = 0 else stalledColumns++
            }
        } finally {
            val restored = solver.replaceObjective(originalObj, ExecutionControl.Never)
            if (restored) driver.clearLastSolved() else driver.resetSyncTracking()
        }
        return changes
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
        return BnbLocalRow(scopedRow(terms, cut.rhs, cut.strict))
    }

    private fun scopedRow(
        terms: List<Pair<Int, ExactLpNumber>>,
        rhs: BigFraction,
        strict: Boolean,
        range: ExactLpBounds? = null,
        global: Boolean = false,
    ): LpScopedRow {
        val slack = range ?: ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict))
        return LpScopedRow(nextLocalRowId++, terms, ExactLpNumber.of(rhs), ExactLpColumn(slack, integral = false),
            ExactLpRow(global = global, strict = strict))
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

    fun currentExactBox(col: Int): ExactBox = nodeExactBoxes[col]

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

    // Run OBBT on open nonlinear arguments using the live LP solver. Returns `null` if OBBT proves
    // infeasibility, or a list of newly closed bound changes otherwise.
    private fun runObbtOnOpenNonlinearColumns(stop: ExecutionControl): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>()
        var probed = 0
        for (col in 0 until graph.numColumns) {
            if (probed >= config.maxObbtColumnsPerNode || stop()) break
            if (!graph.isNonlinearArgument[col]) continue
            if (isColumnBounded(col)) continue
            val colChanges = probeColumnObbt(col, stop) ?: return null
            changes.addAll(colChanges)
            probed++
        }
        return changes
    }

    private fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        if (numericalMode) runFloatObbtOnColumn(col, stop) else runExactObbtOnColumn(col, stop)

    private fun tightenedBranch(node: BnbNode, changes: List<BnbBoundChange>, column: Int = -1) = BnbBranch(
        children = listOf(
            BnbBranchChild(
                boundChanges = changes,
                adapterState = node.adapterState,
                preferred = true,
                dualBoundCap = node.dualBoundCap,
            ),
        ),
        source = BnbBranchSource.ADAPTER,
        column = column,
    )

    private fun buildInfeasibleObbtBranch(col: Int): BnbBranch {
        val contradictory = listOf(
            BnbBoundChange(col, upper = false, ExactLpNumber.of(1L)),
            BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)),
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
        if (value.maxBitLength() <= exactCutAnchorMaxBits) return value
        val scale = BigFraction.ofLong(1L shl exactRoundingBits)
        val scaled = arithmetic.multiply(value.negated(), scale)
        val rounded = arithmetic.divide(scaled.ceil().negated(), scale)
        return when {
            box.lower != null && rounded < box.lower -> box.lower
            box.upper != null && rounded > box.upper -> box.upper
            else -> rounded
        }
    }

    private fun runFloatObbtOnColumn(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        runFloatObbtBatch(intArrayOf(col), includeBounded = false, stop = stop)

    @Suppress("ReturnCount")
    private fun runExactObbtOnColumn(col: Int, stop: ExecutionControl): List<BnbBoundChange>? {
        val exactBox = nodeExactBoxes[col]
        val changes = ArrayList<BnbBoundChange>(2)

        // Whether the side stays consistent, whether or not its probe closes it.
        fun closeSide(upper: Boolean): Boolean {
            val (inf, bound) = probeExactBound(col, upper, stop)
            if (inf) return false
            if (bound != null && bound.fitsSpatialLp()) {
                changes.add(BnbBoundChange(col, upper, ExactLpNumber.of(bound)))
            }
            return true
        }
        if (exactBox.lower == null && !closeSide(upper = false)) return null
        if (exactBox.upper == null && !stop() && !closeSide(upper = true)) return null
        return changes
    }

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildActiveGuardedLocalRows(rows: List<SpatialLinearRow>): List<BnbLocalRow> {
        if (rows.isEmpty()) return emptyList()
        val result = ArrayList<BnbLocalRow>(rows.size)
        val zeroSide = ExactLpSide(ExactLpNumber.of(0L))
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
                val range = when {
                    lo == null -> null
                    lo == hi -> ExactLpBounds(zeroSide, zeroSide)
                    row.strictLower || row.strictUpper || !(hi - lo).fitsSpatialLp() -> null
                    else -> ExactLpBounds(zeroSide, ExactLpSide(ExactLpNumber.of(hi - lo)))
                }
                val lpRow = scopedRow(terms, hi, row.strictUpper, range)
                result.add(BnbLocalRow(lpRow, if (row.readsSlack && !row.strictUpper) row else null))
                if (range != null) continue
            }
            if (lo != null && lo.fitsSpatialLp()) {
                val negTerms = sortedLpTerms(merged, negate = true) ?: continue
                val lpRow = scopedRow(negTerms, lo.negated(), row.strictLower)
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
                val children = splitInteger(node, col, value = 0.5, floorValue = 0L,
                    downEstimate = Double.NaN, upEstimate = Double.NaN, preferUpper = preferTrue)
                return BnbBranch(children, BnbBranchSource.ADAPTER, col)
            }
        }
        return null
    }

    private fun loadCurrentBoxes(cp: PropagationSession?) {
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

    // Whether every change stands without a conflict, or null once an interrupted pin leaves the session partial: its
    // unfinished domain mutation admits no further pin.
    private fun applyBoundsToCp(cp: PropagationSession, changes: List<BnbBoundChange>): Boolean? {
        for (change in changes) {
            val spec = graph.columns[change.column]
            val stands = when (spec.kind) {
                BnbColumnKind.REAL -> continue
                BnbColumnKind.BOOLEAN -> {
                    if (spec.boolVarId < 0) continue
                    cp.pinBoolBound(spec.boolVarId, change) ?: continue
                }
                BnbColumnKind.INTEGER -> {
                    if (spec.intVarId < 0) continue
                    cp.pinIntBound(spec.intVarId, change)
                }
            }
            if (!stands) return false
            if (cp.fixpointCancelled) return null
        }
        return true
    }

    @Suppress("ReturnCount")
    private fun obbtRelaxedDualBound(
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

    private fun currentRowSlack(): DoubleArray {
        val rows = driver.solver.state.rows
        return DoubleArray(rows.size) { i ->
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
    }

    private fun floatRayRefutesWithinTolerance(stop: ExecutionControl): Boolean {
        if (!hasAnyToleranceSlack) return driver.solver.floatRayRefutes(stop)
        return driver.solver.floatRayRefutes(stop, currentRowSlack())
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
        val stoppedBound = if (numericalMode && floatRes != null && floatRes.duals.isNotEmpty()) {
            computeNumericalDualBound(driver.solver.state.ownerWorkingModel(), floatRes)
        } else {
            Double.NEGATIVE_INFINITY
        }
        val bound = if (numericalMode) {
            maxOf(node.dualBound, graph.objectiveLowerBound(nodeBoxes), stoppedBound)
        } else {
            node.dualBound
        }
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

    private fun exactBoxToRealBox(box: ExactBox): RealBox = if (box.isEmpty) RealBox.EMPTY else RealBox(
        box.lower?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
        box.upper?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
    )

    private fun clampRealBounds(point: DoubleArray, nominal: Boolean): DoubleArray? {
        var copy: DoubleArray? = null
        val limit = minOf(point.size, graph.numColumns)
        for (c in 0 until limit) {
            val col = graph.columns[c]
            if (col.kind != BnbColumnKind.REAL) continue
            val v = point[c]
            if (!v.isFinite()) continue
            val lo = if (nominal) col.lower
            else (col.exactLower?.toInwardLowerDouble() ?: Double.NEGATIVE_INFINITY)
            val hi = if (nominal) col.upper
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
            if (!op.readsSlack) continue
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
        if (!op.readsSlack || cut.resultCoeff == 0.0 ||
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

    private fun BigFraction.fitsSpatialLp(): Boolean = maxBitLength() <= maxLpBits

    companion object {
        @Suppress("LongParameterList")
        fun open(
            graph: SpatialExpressionGraph,
            config: SpatialBnbConfig,
            witnessChecker: SpatialWitnessChecker,
            solveContext: LpSolveContext = if (config.numericalMode) {
                LpSolveContext.finite(
                    true, simplexToleranceFor(config.feasibilityTolerance), tuning = config.lpEngineTuning,
                )
            } else {
                LpSolveContext.Production.copy(tuning = config.lpEngineTuning)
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
            val driver = BnbNodeLpDriver(solver, config.tuning)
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
