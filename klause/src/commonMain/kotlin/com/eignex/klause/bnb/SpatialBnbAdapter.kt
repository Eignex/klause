package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactLinearCut
import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NumericalLinearCut
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.ir.isTranscendental
import com.eignex.klause.lp.bnb.BnbDualBoundCertifier
import com.eignex.klause.lp.bnb.BnbNodeCutRounds
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.NodeInfeasibleCheck
import com.eignex.klause.lp.bnb.ReducedCostFixing
import com.eignex.klause.lp.bnb.confirmInfeasibleRay
import com.eignex.klause.lp.bnb.interpretFloatNodeLp
import com.eignex.klause.lp.bnb.isCutTailingOff
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.bnb.relaxedDualBound
import com.eignex.klause.lp.bnb.solveExactNodeLp
import com.eignex.klause.lp.cut.BqpCut
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RltCut
import com.eignex.klause.lp.cut.perRoundCutWorkLimit
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.simplexToleranceFor
import com.eignex.klause.lp.lp
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER_DOUBLE
import com.eignex.klause.util.addTerm
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.collections.sortedKeys
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextUp
import kotlin.math.round
import kotlin.math.sqrt

/**
 * Spatial branch-and-bound [BnbLpAdapter] over a unified [SpatialExpressionGraph].
 *
 * - Runs FBBT ([SpatialPropagator]) and generates fresh linear estimators from
 *   [NonlinearFunctionTable] as scoped [BnbLocalRow]s on every node.
 * - Interleaves real-bound splits with Boolean/integer splits in the shared [BnbEngine] tree
 *   without waiting for finite coordinates to be pinned.
 * - Never branches on purely linear real columns (`!graph.isNonlinearArgument[col]`).
 * - In numerical mode (`config.numericalMode == true`), runs float simplex and
 *   [BnbDualBoundCertifier] exclusively with zero exact certification.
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
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
    private val onDualBound: ((Double, BigFraction?) -> Unit)? = null,
) : BnbLpAdapter, AutoCloseable {

    private val cpTrail = session?.let { cp ->
        BnbCpTrail(cp, rootCpLevel) { step -> applyBoundsToCp(cp, step.boundChanges) }
    }
    private val nodeBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val rootBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val hasDiscreteColumns: Boolean = graph.columns.any { it.kind != BnbColumnKind.REAL }
    private val singleObjColumn: Int = run {
        val col = graph.singleObjectiveColumn()
        if (col >= 0 && graph.columns[col].kind == BnbColumnKind.REAL) col else -1
    }
    private val singleObjPositive: Boolean =
        singleObjColumn >= 0 && (graph.objective?.coefficients?.get(singleObjColumn) ?: 0.0) > 0.0
    var bestLocalIncumbentObjective: Double = Double.POSITIVE_INFINITY
        private set
    private var dependedOnExternalCutoff: Boolean = false
    private var emittedRootEstimators: Boolean = false
    private val syncedBoxes = Array(graph.numColumns) { RealBox.ENTIRE }
    private val syncedExactBoxes = Array(graph.numColumns) { ExactBox.ENTIRE }
    private val boxUndoDepths = IntArrayList()
    private val boxUndoCols = IntArrayList()
    private val boxUndoPrevBoxes = ArrayList<RealBox>()
    private val exactBoxUndoPrevBoxes = ArrayList<ExactBox>()
    private val emittedGuardedFlags = BooleanArray(graph.guardedRows.size)
    private val emittedGuardedList = IntArrayList()
    private val emittedGuardedDepths = IntArrayList()
    private val opRefreshScratch = BooleanArray(graph.ops.size)
    private val maxLpBits = config.tuning.spatialMaxLpBits
    private val exactCutAnchorMaxBits = config.tuning.spatialExactCutAnchorMaxBits
    private val exactRoundingBits = config.tuning.spatialExactRoundingBits
    private val nodeExactBoxes = Array(graph.numColumns) { graph.columns[it].exactBox() }
    private val hasAnyToleranceSlack: Boolean =
        baseRowSources.any { it != null } ||
            graph.guardedRows.any { it.row.readsSlack } ||
            ((config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0) &&
                graph.ops.any { it.readsSlack })
    private val certifier = BnbDualBoundCertifier(
        solveContext = solveContext,
        numericalMode = config.numericalMode,
        sink = sink,
        objectiveConstant = 0L,
        retainCitations = hasAnyToleranceSlack,
        useContinuousNonIntegralBound = true,
        roundExactIntegralBound = false,
    )
    private val hasOperatorResidualSlack: Boolean =
        config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0
    private val quadraticCuts by lazy(LazyThreadSafetyMode.NONE) {
        SpatialQuadraticCuts.build(graph, hasOperatorResidualSlack)
    }
    private val productOpCount: Int = graph.ops.count { it.operator == NonlinearOperator.Product }
    private val primalCandidates = SpatialPrimalCandidates(
        this, nodeBoxes, witnessChecker, solveContext, sink, extraPrimalProposals,
        tryRootSplit = !hasDiscreteColumns && graph.guardedRows.isEmpty() &&
            productOpCount > 0 && productOpCount == graph.ops.size,
    )
    private val branching = SpatialBranching(graph, config, driver, nodeBoxes, nodeExactBoxes, ::probeColumnObbt)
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
    private val maxFbbtLpBound = graph.maxFbbtLpBound()
    private var nextLocalRowId = driver.solver.state.rows.lastId + 100_000L
    private var yieldedNodeLp: BnbNode? = null
    private var lastPauseCallback: (() -> Boolean)? = null
    private var preCutWitness: BnbIncumbentCheck.Feasible? = null
    private var syncedDualBoundCap: Double = Double.POSITIVE_INFINITY
    private val capUndoDepths = IntArrayList()
    private val capUndoPrevCaps = ArrayList<Double>()
    var lastConflictColumn: Int? = null
        private set
    val spatialSplits: Long get() = branching.spatialSplits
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
        branching.pseudocosts = store
    }

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        if (numericalMode && config.optimalityTolerance == null && (!incumbent.isFinite() || !bound.isFinite())) {
            return false
        }
        return closesExactGap(incumbent, exactIncumbent, bound, exactBound, requireExact = !numericalMode) { inc, bnd ->
            config.optimalityTolerance.closesGap(inc, bnd)
        }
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

        // 5. Push FBBT-tightened bounds and refreshed estimators to CP and the LP. At non-root nodes in numerical mode,
        //    defer unfixed-operand envelope refreshes to `separateNodeCuts` so non-violated or bound-pruned nodes
        //    preserve the live simplex LU factorization.
        val outcome = syncTightenedBoxes(stop, deferUnfixed = numericalMode && node.depth > 0, syncDualBoundCap)
        if (outcome !is BnbPropagationOutcome.Consistent) return outcome
        recordSyncedDualBoundCap(driver.solver.state.depth, syncDualBoundCap)
        if (outcome.boundChanges.isNotEmpty()) cpTrail?.retainPins()
        return outcome
    }

    // Pushes the tightened boxes to CP and the LP, then builds linear estimators ONLY for operators whose operand
    // boxes tightened meaningfully relative to the active synced path, plus newly active guarded rows.
    private fun syncTightenedBoxes(
        stop: ExecutionControl,
        deferUnfixed: Boolean,
        dualBoundCap: Double,
    ): BnbPropagationOutcome {
        val extraBounds = collectTightenedBounds(session)
        applyBounds(extraBounds, stop)?.let { return it }
        val activated = collectNewlyActiveGuardedIndices()
        val refreshedCols = collectRefreshedEstimatorColumns()
        val opRows = buildIncrementalEstimatorRows(refreshedCols, stop, deferUnfixed)
        val guardedLocalRows = buildActiveGuardedLocalRows(
            List(activated.size) { graph.guardedRows[activated[it]].row },
        )
        val estimatorRows = when {
            opRows.isEmpty() -> guardedLocalRows
            guardedLocalRows.isEmpty() -> opRows
            else -> opRows + guardedLocalRows
        }
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (estimatorRows.isNotEmpty()) {
            driver.applyNodeEdits(emptyList(), estimatorRows, stop).lpRejection(stop)?.let { return it }
        }
        commitSyncedState(driver.solver.state.depth, refreshedCols, activated)
        return BnbPropagationOutcome.Consistent(extraBounds, estimatorRows, dualBoundCap)
    }

    // Applies bound changes to CP and then to the LP. Returns how the node ends when they do not stand.
    private fun applyBounds(changes: List<BnbBoundChange>, stop: ExecutionControl): BnbPropagationOutcome? {
        if (changes.isEmpty()) return null
        val pinned = if (session == null) true else applyBoundsToCp(session, changes)
        return when (pinned) {
            true -> driver.applyNodeEdits(changes, emptyList(), stop).lpRejection(stop)
            false -> BnbPropagationOutcome.Infeasible()
            null -> BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
    }

    private fun tightenNodeBoxes(changes: List<BnbBoundChange>) {
        for (change in changes) {
            val old = nodeBoxes[change.column]
            val bound = change.bound.toDouble()
            nodeBoxes[change.column] = if (change.upper) {
                RealBox(old.lower, minOf(old.upper, bound))
            } else {
                RealBox(maxOf(old.lower, bound), old.upper)
            }
        }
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

    override fun solveNodeLp(node: BnbNode, warm: Any?, stop: ExecutionControl): BnbNodeLpResult =
        solveNodeLp(node, warm, stop) { false }

    override fun solveNodeLp(
        node: BnbNode,
        warm: Any?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        val warmBasis = warm as? Basis
        if (!numericalMode || !driver.hasPendingFloat(node)) sink.lp.observeNodePass()
        if (!numericalMode) {
            sink.lp.observeSolve()
            return solveExactNodeLp(
                driver = driver,
                certifier = certifier,
                node = node,
                warm = warmBasis,
                numColumns = numColumns,
                claim = if (config.satisfactionOnly) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
                sink = sink,
                stop = stop.includingStop(ExecutionControl { shouldPause() }),
                onQuery = { lpQueries++ },
                onRefutation = { lpRefutations++ },
                fallback = { res, iters -> fallbackNodeResult(node, res, iters, stop) },
            )
        }
        val allowance = spatialNodeLpAllowance()
        lastPauseCallback = shouldPause
        val outcome = driver.solveNodeFloat(
            node, warmBasis, stop, sink.lp, shouldPause, allowance = allowance,
            checkInfeasible = ::checkInfeasibleRay,
        )
        if (outcome.paused) return cancelledNodeLp(outcome.pivots, paused = true)
        yieldedNodeLp = node.takeIf {
            allowance != null && (outcome.termination == LpFloatTermination.PIVOTS ||
                outcome.termination == LpFloatTermination.WORK ||
                outcome.termination == LpFloatTermination.NUMERICAL)
        }
        return interpretNumericalLpResult(
            node,
            outcome.termination,
            outcome.result,
            outcome.pivots,
            stop,
            outcome.infeasibleCheck,
            outcome.basisDiscarded,
        )
    }

    fun spatialNodeLpAllowance(): LpFloatAllowance? {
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

    @Suppress("LongParameterList")
    private fun interpretNumericalLpResult(
        node: BnbNode,
        term: LpFloatTermination?,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
        infeasibleCheck: NodeInfeasibleCheck? = null,
        basisDiscarded: Boolean = false,
    ): BnbNodeLpResult = interpretFloatNodeLp(
        driver = driver,
        certifier = certifier,
        term = term,
        floatRes = floatRes,
        iters = iters,
        numColumns = numColumns,
        hasObjective = true,
        objectiveConstant = 0.0,
        stop = stop,
        // Nonlinear envelopes over wide boxes mix magnitudes the simplex tolerances cannot resolve, so only a
        // checked ray that still contradicts the tolerance-relaxed rows closes the node; otherwise it keeps its
        // inherited bound, tests the node box midpoint, and splits.
        onInfeasible = { _, count ->
            confirmInfeasibleRay(
                infeasibleCheck = infeasibleCheck,
                basisDiscarded = basisDiscarded,
                iters = count,
                sink = sink,
                stop = stop,
                classify = ::checkInfeasibleRay,
                fallback = { retainWarmBasis ->
                    fallbackNodeResult(
                        node,
                        null,
                        count,
                        stop,
                        primalCandidates.boxMidpointPrimal(),
                        retainWarmBasis = retainWarmBasis,
                    )
                },
            )
        },
        fallback = { res, count ->
            fallbackNodeResult(node, res, count, stop, retainWarmBasis = !basisDiscarded)
        },
    )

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
        val point = primalCandidates.roundDiscreteAndRepair(result.primal, stop) ?: return null
        val accepted = primalCandidates.tryWitness(point, null, stop) ?: return null
        return accepted.feasible(canCloseLeaf = false)
    }

    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? {
        // 1. Branch an unfixed guarded-row activator first so conditional/disjunctive constraints activate
        //    and bound otherwise-unconstrained coordinates before splitting open continuous domains.
        branching.findUnfixedGuardedActivatorBranch(node, result.primal)?.let { return it }

        // 2. Try OBBT on open nonlinear arguments to close unbounded sides.
        val obbtChanges = runObbtOnOpenNonlinearColumns(stop) ?: return branching.buildInfeasibleObbtBranch(0)
        if (obbtChanges.isNotEmpty()) return branching.tightenedBranch(node, obbtChanges)
        // 3. Otherwise split an open nonlinear argument at a finite pivot (0 or LP coordinate).
        for (col in 0 until graph.numColumns) {
            if (!graph.isNonlinearArgument[col]) continue
            if (branching.isColumnBounded(col)) continue
            if (graph.columns[col].kind == BnbColumnKind.INTEGER) {
                val box = nodeBoxes[col]
                val p = result.primal.getOrElse(col) { 0.0 }
                val below = branching.openIntegerSplit(col, box, p) ?: continue
                return branching.integerSplitBranch(node, col, below + 0.5, below, BnbBranchSource.ADAPTER)
            }
            if (graph.columns[col].kind != BnbColumnKind.REAL) continue
            branching.splitOpenRealColumn(node, col, result.primal)?.let { return it }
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
            result.lpBasis,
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
        if (witnessesExactPoint(node, initial, stop)) return initial
        val roundWorkLimit = perRoundCutWorkLimit(cutTuning.rootCutWorkLimit, maxRounds)
        val rounds = BnbNodeCutRounds(driver, sink, initial, graph.numColumns, numericalMode)
        var totalAdded = 0
        var stalledRounds = 0

        if (quadraticCuts.hasStructure || useLazyMcCormick || canSeparateMip) {
            for (round in 0 until maxRounds) {
                val roundCap = minOf(maxPerRound, maxRootCuts - totalAdded)
                if (stop() || roundCap <= 0) break
                val lazyCuts = if (useLazyMcCormick) {
                    separateViolatedMcCormickRows(
                        primal = rounds.current.primal,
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
                        primal = rounds.current.primal,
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
                    separateMipRootCutRows(rounds.current, mipBudget, roundWorkLimit, stop)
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
                val prevObjective = rounds.current.objective
                rounds.resolve(cuts, stop) { basis -> solveNodeLp(node, basis, stop) }?.let { return it }
                if (rounds.finished) break
                val objective = rounds.current.objective
                if (!config.satisfactionOnly && prevObjective.isFinite() && objective.isFinite()) {
                    if (isCutTailingOff(prevObjective, objective, cutTuning.cutTailingOffRelative)) {
                        stalledRounds++
                        if (stalledRounds >= 2) break
                    } else {
                        stalledRounds = 0
                    }
                }
            }
        }

        // Work-funded bounded OBBT at root in numerical mode to tighten McCormick/secant boxes before branching.
        if (canRunBoundedObbt && !rounds.current.isFallback && !stop()) {
            val obbt = runRootBoundedObbt(node, rounds.current, stop)
            if (obbt !is BnbNodeLpResult.Optimal) {
                rounds.absorb(obbt, stop)?.let { return it }
            } else if (obbt !== rounds.current) {
                rounds.adopt(obbt)
            }
        }
        return rounds.result()
    }

    private fun BnbNodeLpResult.Optimal.exactPrimal(): List<BigFraction>? =
        (exactEvidence as? CertifiedLpResult)?.witness?.primal?.takeIf { it.size >= graph.numColumns }

    // In exact satisfaction mode, an initial LP point that is already a witness needs no cuts.
    private fun witnessesExactPoint(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): Boolean {
        if (numericalMode || !config.satisfactionOnly) return false
        val exactPrimal = initial.exactPrimal() ?: return false
        if (!primalCandidates.inspectDiscreteFractionality(initial.primal).allIntegral) return false
        val accepted = primalCandidates.tryWitness(initial.primal, exactPrimal, stop) ?: return false
        preCutWitness = primalCandidates.buildFeasibleOutcome(node, accepted, initial, isExactPoint = true)
        return true
    }

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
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
        val cert = certifier.floatCertificate(workingModel, result.duals, stop)
            ?: return BnbPropagationOutcome.Consistent()
        val lowerBound = if (hasAnyToleranceSlack) {
            relaxedDualBound(workingModel, cert, currentRowSlack()) ?: return BnbPropagationOutcome.Consistent()
        } else {
            cert.continuousLowerBound
        }
        val fixing = ReducedCostFixing.of(
            workingModel, cert, cutoff, solveContext.feasibilityTolerance, lowerBound = lowerBound,
        ) ?: return BnbPropagationOutcome.Consistent()
        val fromExternal = externalCutoff() < bestLocalIncumbentObjective
        fun infeasible(): BnbPropagationOutcome {
            if (fromExternal) dependedOnExternalCutoff = true
            return BnbPropagationOutcome.Infeasible()
        }
        if (fixing.infeasible) return infeasible()
        val n = minOf(workingModel.n, graph.numColumns)
        val changes = ArrayList<BnbBoundChange>()
        val minImp = config.tuning.spatialMinImprovement
        for (col in 0 until n) {
            val real = graph.columns[col].kind == BnbColumnKind.REAL
            val box = nodeBoxes[col]
            fixing.onBoxBound(col, box.lower, box.upper, real, onEmpty = { return infeasible() }) { upper, next ->
                if (abs(next) <= maxFbbtLpBound) {
                    val tightened = if (upper) RealBox(box.lower, next) else RealBox(next, box.upper)
                    if (!real || shouldRefreshNumericalBox(box, tightened, minImp)) {
                        BigFraction.ofDouble(next)?.takeIf { it.fitsSpatialLp() }?.let { bf ->
                            changes.add(BnbBoundChange(col, upper, bf))
                        }
                    }
                }
            }
        }
        if (changes.isEmpty()) return BnbPropagationOutcome.Consistent()
        applyBounds(changes, stop)?.let {
            if (it is BnbPropagationOutcome.Infeasible && fromExternal) dependedOnExternalCutoff = true
            return it
        }
        cpTrail?.retainPins(cutoffRelative = true)
        tightenNodeBoxes(changes)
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
        if (witnessesExactPoint(node, initial, stop)) return initial
        val rounds = BnbNodeCutRounds(driver, sink, initial, graph.numColumns, numericalMode)

        for (round in 0 until config.maxTangentRoundsPerNode) {
            if (stop()) return cancelledNodeLp(rounds.iterations)
            val currentPrimal = rounds.current.primal
            val tangentCuts =
                separateViolatedTangents(node.depth, currentPrimal, rounds.current.exactPrimal(), stop)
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
            quadraticCutsAdded += quadCuts.size
            rounds.resolve(cuts, stop) { basis -> solveNodeLp(node, basis, stop) }?.let { return it }
            if (rounds.finished) break
        }
        return rounds.result()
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
        val currentExactPrimal = result.exactPrimal()

        // 1. Inspect discrete integrality and check original-source witnesses (primal + repaired).
        val discreteInfo = primalCandidates.inspectDiscreteFractionality(currentPrimal)
        var nonClosingIncumbent: BnbIncumbentCheck.Feasible? = null
        if (currentPrimal.size >= graph.numColumns) {
            val candidate = if (discreteInfo.allIntegral) {
                primalCandidates.tryIntegralPrimalCandidates(node, currentPrimal, currentExactPrimal, result, stop)
            } else {
                primalCandidates.tryFractionalDiscretePrimalCandidates(node, currentPrimal, result, stop)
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
        if (discreteInfo.allIntegral && primalCandidates.hasViolatedUnfixedGuardedRow(currentPrimal)) {
            branching.findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
                return finish(BnbIncumbentCheck.NeedsBranching(it))
            }
        }

        // 3. Evaluate nonlinear operator violations and choose between spatial real split and discrete split.
        val violation = branching.findWorstNonlinearViolation(currentPrimal, stop)
        val hasRealViolation = violation != null && violation.violation > branching.violationTolerance(violation.scale)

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
            val splitBranch = branching.buildSpatialBranchForViolation(node, violation, currentPrimal, stop)
            if (splitBranch != null) return finish(BnbIncumbentCheck.NeedsBranching(splitBranch))
            // Violation exists but every operand of the worst op hit the minimum box width floor.
            // If discrete coordinates are still fractional, let the discrete brancher split them first.
            if (!discreteInfo.allIntegral) {
                return finish(BnbIncumbentCheck.NeedsBranching(null))
            }
            // All discrete coordinates are integral and violated nonlinear ops can no longer be split:
            // check if any other violated op still has a splittable nonlinear real argument.
            val altBranch = branching.findAnySplittableNonlinearBranch(node, currentPrimal)
            if (altBranch != null) return finish(BnbIncumbentCheck.NeedsBranching(altBranch))

            // Rule 4: minimum box width or uncloseable open side -> mark unresolved leaf, NEVER silently prune.
            return finish(unresolvedOrRetryYieldedLp(node, result, stop))
        }

        if (!discreteInfo.allIntegral) {
            return finish(BnbIncumbentCheck.NeedsBranching(null))
        }

        // Discrete coordinates are integral and no nonlinear op violated beyond tolerance, yet source check failed
        // (for instance a slightly tighter original residual, unfixed guarded-row activator, or strict boundary).
        branching.findUnfixedGuardedActivatorBranch(node, currentPrimal)?.let {
            return finish(BnbIncumbentCheck.NeedsBranching(it))
        }
        val fallbackSpatial = branching.findAnySplittableNonlinearBranch(node, currentPrimal)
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
            checkInfeasible = ::checkInfeasibleRay,
        )
        if (outcome.paused) return BnbIncumbentCheck.Paused
        val solved = interpretNumericalLpResult(
            node,
            outcome.termination,
            outcome.result,
            outcome.pivots,
            stop,
            outcome.infeasibleCheck,
            outcome.basisDiscarded,
        )
        val optimum = solved as? BnbNodeLpResult.Optimal
        if (optimum?.isFallback == true) return unresolvedLeaf(node, optimum)
        return when (val separated = if (optimum == null) solved else separateNodeCuts(node, optimum, stop)) {
            is BnbNodeLpResult.Infeasible -> BnbIncumbentCheck.Infeasible
            is BnbNodeLpResult.Indeterminate -> if (separated.paused) {
                BnbIncumbentCheck.Paused
            } else {
                BnbIncumbentCheck.Indeterminate(separated.reason)
            }
            is BnbNodeLpResult.Unbounded -> {
                checkUnbounded(node, separated, stop)?.let { return BnbIncumbentCheck.Unbounded(it) }
                unboundedIncumbent(node, separated, stop)?.let { return it }
                onUnboundedRelaxation(node, separated, stop)?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                unresolvedLeaf(node, optimum ?: result)
            }
            is BnbNodeLpResult.Optimal -> checkPrimalPoint(node, separated, stop)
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

    override fun fallbackBranch(node: BnbNode, result: BnbNodeLpResult.Optimal, stop: ExecutionControl): BnbBranch? =
        branching.fallbackBranch(node, result)

    override fun createIntegerChildren(
        node: BnbNode,
        split: BranchSelection.Split,
        objective: Double,
    ): List<BnbBranchChild> = split.children(objective, node.adapterState, node.adapterState, node.dualBoundCap)

    override fun close() {
        certifier.clearCache()
        cpTrail?.clear()
        session?.releaseRetainedState()
        driver.close()
    }

    private fun popSyncedStateAbove(lcaDepth: Int) {
        while (boxUndoDepths.size > 0 && boxUndoDepths[boxUndoDepths.size - 1] > lcaDepth) {
            val last = boxUndoDepths.size - 1
            boxUndoDepths.removeAtSwap(last)
            val col = boxUndoCols[last]
            boxUndoCols.removeAtSwap(last)
            syncedBoxes[col] = boxUndoPrevBoxes.removeAt(last)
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
                if (depth > 0) {
                    boxUndoDepths.add(depth)
                    boxUndoCols.add(c)
                    boxUndoPrevBoxes.add(syncedBoxes[c])
                    exactBoxUndoPrevBoxes.add(syncedExactBoxes[c])
                }
                syncedBoxes[c] = nodeBoxes[c]
                syncedExactBoxes[c] = nodeExactBoxes[c]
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
            if (g.activeIn(nodeBoxes[g.activatorColumn])) newlyActive.add(gIdx)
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

    private fun addGlobalTangent(
        rows: MutableList<BnbLocalRow>,
        op: SpatialOpNode,
        cut: NumericalLinearCut,
        anchor: DoubleArray,
    ) {
        rows.add(numericalCutToLocalRow(op, cut, globalCut = true, permanent = true) ?: return)
        globalTangentsAdded++
        opGlobalTangentsAdded[op.id]++
        if (op.arguments.size == 1) recordGlobalAnchor(op.id, anchor[0])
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
                val cutScale = if (op.quotientDivisorArg >= 0) {
                    val divMag = abs(anchor[op.quotientDivisorArg])
                    if (divMag.isFinite() && divMag < 1.0) divMag else 1.0
                } else {
                    1.0
                }
                for (cut in numericalEstimators(op, anchor, stop)) {
                    if (!cutMatchesNeed(need, cut)) continue
                    val viol = cut.violation(anchor, yVal)
                    if (!viol.isFinite() || viol <= tol * maxOf(cutScale, abs(cut.rhs))) continue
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
                            addGlobalTangent(rows, op, cut, anchor)
                            continue
                        }
                    }
                    if (canPromote && isRootBoxConvex) {
                        val argCol = op.arguments[0]
                        if (isWellSpacedGlobalAnchor(op.id, argCol, anchor[0])) {
                            val rootArgBox = rootBoxes[argCol]
                            if (nodeBoxes[argCol] == rootArgBox) {
                                addGlobalTangent(rows, op, cut, anchor)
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
                                    addGlobalTangent(rows, op, bestRoot, anchor)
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
        val lpRow = scopedRow(terms, ExactLpNumber.of(cut.rhs), strict = false, global = true)
        val perm = globalTangentsAdded < config.tuning.spatialMaxGlobalTangents.toLong()
        if (perm) globalTangentsAdded++
        return BnbLocalRow(lpRow, origin = null, permanent = perm)
    }

    private fun rltCutToLocalRow(cut: RltCut, globalCut: Boolean): BnbLocalRow? {
        if (cut.columns.isEmpty()) return null
        val exactCoeffs = cut.exactCoefficients.takeIf { cut.exactRhs != null }
        fun number(exact: BigFraction?, value: Double): ExactLpNumber? =
            (exact ?: BigFraction.ofDouble(value))?.takeIf { it.fitsSpatialLp() }?.let { ExactLpNumber.of(it) }

        val rhs = number(cut.exactRhs.takeIf { exactCoeffs != null }, cut.rhs) ?: return null
        val terms = cut.columns.indices.map { i ->
            cut.columns[i] to (number(exactCoeffs?.get(i), cut.coefficients[i]) ?: return null)
        }
        return BnbLocalRow(
            scopedRow(terms, rhs, strict = false, global = globalCut),
            origin = rltCutOriginSlack(cut, nodeBoxes),
        )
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
            val cutScale = if (op.quotientDivisorArg >= 0) {
                val divMag = abs(anchor[op.quotientDivisorArg])
                if (divMag.isFinite() && divMag < 1.0) divMag else 1.0
            } else {
                1.0
            }
            for (cut in numericalEstimators(op, anchor = null, stop)) {
                if (!cutMatchesNeed(need, cut)) continue
                val viol = cut.violation(anchor, yVal)
                if (!viol.isFinite() || viol <= tol * maxOf(cutScale, abs(cut.rhs))) continue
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
            merged.addTerm(op.arguments[cut.argIndices[k]], bf)
        }
        if (cut.resultCoeff != 0.0) {
            val bf = BigFraction.ofDouble(cut.resultCoeff) ?: return null
            merged.addTerm(op.result, bf)
        }
        val rhsBf = BigFraction.ofDouble(cut.rhs) ?: return null
        if (!rhsBf.fitsSpatialLp()) return null
        val terms = sortedLpTerms(merged) ?: return null
        val row = scopedRow(terms, ExactLpNumber.of(rhsBf), cut.strict, global = globalCut)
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
            basis = res.lpBasis,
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

        applyBounds(changes, stop)?.let { return it.toRejectedLp() }
        tightenNodeBoxes(changes)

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
        val outcome = syncTightenedBoxes(stop, deferUnfixed = false, Double.POSITIVE_INFINITY)
        if (outcome !is BnbPropagationOutcome.Consistent) return outcome.toRejectedLp()
        for (c in 0 until graph.numColumns) rootBoxes[c] = nodeBoxes[c]
        cpTrail?.retainPins()
        return solveNodeLp(node, warm = null, stop = stop)
    }

    private fun runFloatObbtBatch(
        columns: IntArray,
        includeBounded: Boolean,
        stop: ExecutionControl,
        maxTotalPivots: Int = 0,
        maxStallColumns: Int = 0,
    ): List<BnbBoundChange>? = BnbObbtProber.runFloatBatch(
        driver = driver,
        columns = columns,
        boxes = nodeBoxes,
        feasibilityTolerance = solveContext.feasibilityTolerance,
        iterationLimit = config.obbtIterationLimit,
        restartLimit = config.tuning.spatialNodeLpMaxRestarts,
        rowSlack = if (hasAnyToleranceSlack) currentRowSlack() else null,
        maxLpBound = maxFbbtLpBound,
        minImprovement = config.tuning.spatialMinImprovement,
        shouldRefresh = ::shouldRefreshNumericalBox,
        fitsLp = { it.fitsSpatialLp() },
        includeBounded = includeBounded,
        stop = stop,
        maxTotalPivots = maxTotalPivots,
        maxStallColumns = maxStallColumns,
    )

    private fun exactCutToLocalRow(op: SpatialOpNode, cut: ExactLinearCut): BnbLocalRow? {
        if (!cut.rhs.fitsSpatialLp()) return null
        val merged = MutableIntObjectMap<BigFraction>(cut.argIndices.size + 1)
        for (k in cut.argIndices.indices) {
            val v = cut.argCoeffs[k]
            if (!v.fitsSpatialLp()) return null
            merged.addTerm(op.arguments[cut.argIndices[k]], v)
        }
        if (!cut.resultCoeff.fitsSpatialLp()) return null
        merged.addTerm(op.result, cut.resultCoeff)
        val terms = sortedLpTerms(merged) ?: return null
        return BnbLocalRow(scopedRow(terms, ExactLpNumber.of(cut.rhs), cut.strict))
    }

    private fun scopedRow(
        terms: List<Pair<Int, ExactLpNumber>>,
        rhs: ExactLpNumber,
        strict: Boolean,
        range: ExactLpBounds? = null,
        global: Boolean = false,
    ): LpScopedRow {
        val slack = range ?: ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict))
        return LpScopedRow(nextLocalRowId++, terms, rhs, ExactLpColumn(slack, integral = false),
            ExactLpRow(global = global, strict = strict))
    }

    private fun sortedLpTerms(
        merged: MutableIntObjectMap<BigFraction>,
        negate: Boolean = false,
    ): List<Pair<Int, ExactLpNumber>>? {
        if (merged.isEmpty()) return null
        val cols = merged.sortedKeys()
        if (cols.any { !merged.getValue(it).fitsSpatialLp() }) return null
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

    fun probeExactBound(col: Int, upper: Boolean, stop: ExecutionControl): Pair<Boolean, BigFraction?> =
        BnbObbtProber.probeExactBound(
            driver = driver,
            col = col,
            upper = upper,
            stop = stop,
            onQuery = { lpQueries++ },
            onRefutation = { lpRefutations++ },
        )

    // Run OBBT on open nonlinear arguments using the live LP solver. Returns `null` if OBBT proves
    // infeasibility, or a list of newly closed bound changes otherwise.
    private fun runObbtOnOpenNonlinearColumns(stop: ExecutionControl): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>()
        var probed = 0
        for (col in 0 until graph.numColumns) {
            if (probed >= config.maxObbtColumnsPerNode || stop()) break
            if (!graph.isNonlinearArgument[col]) continue
            if (branching.isColumnBounded(col)) continue
            val colChanges = probeColumnObbt(col, stop) ?: return null
            changes.addAll(colChanges)
            probed++
        }
        return changes
    }

    private fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        if (numericalMode) runFloatObbtOnColumn(col, stop) else runExactObbtOnColumn(col, stop)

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

    private fun runExactObbtOnColumn(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        BnbObbtProber.runExactOnColumn(
            driver = driver,
            col = col,
            exactBox = nodeExactBoxes[col],
            fitsLp = { it.fitsSpatialLp() },
            stop = stop,
            onQuery = { lpQueries++ },
            onRefutation = { lpRefutations++ },
        )

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth")
    private fun buildActiveGuardedLocalRows(rows: List<SpatialLinearRow>): List<BnbLocalRow> {
        if (rows.isEmpty()) return emptyList()
        val result = ArrayList<BnbLocalRow>(rows.size)
        val zeroSide = ExactLpSide(ExactLpNumber.of(0L))
        for (row in rows) {
            val merged = MutableIntObjectMap<BigFraction>(row.columns.size)
            for (k in row.columns.indices) merged.addTerm(row.columns[k], row.exactCoeff(k))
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
                val lpRow = scopedRow(terms, ExactLpNumber.of(hi), row.strictUpper, range)
                result.add(BnbLocalRow(lpRow, if (row.readsSlack && !row.strictUpper) row else null))
                if (range != null) continue
            }
            if (lo != null && lo.fitsSpatialLp()) {
                val negTerms = sortedLpTerms(merged, negate = true) ?: continue
                val lpRow = scopedRow(negTerms, ExactLpNumber.of(lo.negated()), row.strictLower)
                result.add(BnbLocalRow(lpRow, if (row.readsSlack && !row.strictLower) row else null))
            }
        }
        return result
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
                changes.add(BnbBoundChange(c, upper = false, nextLo))
            }
            if (nextHi != null && nextHi.fitsSpatialLp() && (curHi == null || nextHi < curHi)) {
                changes.add(BnbBoundChange(c, upper = true, nextHi))
            }
        }
        return changes
    }

    private fun applyBoundsToCp(cp: PropagationSession, changes: List<BnbBoundChange>): Boolean? {
        for (change in changes) {
            val spec = graph.columns[change.column]
            val variable = when (spec.kind) {
                BnbColumnKind.REAL -> continue
                BnbColumnKind.BOOLEAN -> spec.boolVarId
                BnbColumnKind.INTEGER -> spec.intVarId
            }
            if (variable < 0) continue
            val applied = cp.pinColumnBound(variable, spec.kind == BnbColumnKind.BOOLEAN, change)
            if (applied != true) return applied
        }
        return true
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

    private fun floatRayRefutesWithinTolerance(stop: ExecutionControl): Boolean =
        driver.floatRayRefutes(stop, if (hasAnyToleranceSlack) currentRowSlack() else null)

    private fun checkInfeasibleRay(stop: ExecutionControl): NodeInfeasibleCheck =
        driver.checkInfeasibleRay(stop, if (hasAnyToleranceSlack) currentRowSlack() else null)

    // Without an LP bound the propagated ranges still bound the objective. A box far beyond the incumbent would
    // otherwise keep its parent's bound and be split ahead of the boxes that can improve on it.
    @Suppress("LongParameterList")
    private fun fallbackNodeResult(
        node: BnbNode,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
        fallbackPrimal: DoubleArray? = null,
        retainWarmBasis: Boolean = true,
    ): BnbNodeLpResult.Optimal {
        val stoppedBound = if (numericalMode && floatRes != null && floatRes.duals.isNotEmpty()) {
            certifier.computeNumericalDualBound(driver.solver.state.ownerWorkingModel(), floatRes, stop)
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
            basis = floatRes?.basis ?: if (retainWarmBasis) node.warmBasis else null,
            iterations = iters,
            isFallback = true,
        )
    }

    private fun exactBoxToRealBox(box: ExactBox): RealBox = if (box.isEmpty) RealBox.EMPTY else RealBox(
        box.lower?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
        box.upper?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
    )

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
        val absSlack = op.effectiveOperatorAbsTol(nodeBoxes, config.operatorResidualAbsTol)
        val slack = maxOf(absSlack, (effRel * yMag).nextUp())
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
            val driver = BnbNodeLpDriver.open(base.model, solveContext, stop, config.tuning)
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
