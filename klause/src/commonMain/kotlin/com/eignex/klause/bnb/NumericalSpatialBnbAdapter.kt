package com.eignex.klause.bnb

import com.eignex.klause.arithmetic.nonlinear.NonlinearFunctionTable
import com.eignex.klause.arithmetic.nonlinear.NumericalLinearCut
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.NonlinearOperator
import com.eignex.klause.lp.bnb.BnbDualBoundCertifier
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.NodeInfeasibleCheck
import com.eignex.klause.lp.bnb.ReducedCostFixing
import com.eignex.klause.lp.bnb.confirmInfeasibleRay
import com.eignex.klause.lp.bnb.interpretFloatNodeLp
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.bnb.relaxedDualBound
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpFloatTermination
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
import com.eignex.klause.util.toOutwardLowerDouble
import com.eignex.klause.util.toOutwardUpperDouble
import com.eignex.util.collections.IntArrayList
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.nextUp
import kotlin.math.sqrt

// Purely numerical (binary64 float simplex and outward interval) spatial branch-and-bound adapter.
@Suppress("LongParameterList", "TooManyFunctions")
internal class NumericalSpatialBnbAdapter(
    graph: SpatialExpressionGraph,
    driver: BnbNodeLpDriver,
    config: SpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    solveContext: LpSolveContext,
    sink: SolveStatsSink,
    private val baseRowSources: List<SpatialLinearRow?> = emptyList(),
    private val session: PropagationSession? = null,
    rootCpLevel: Int = 0,
    private val checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = null,
    extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
    private val externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
    private val externalExactCutoff: () -> BigFraction? = { null },
    private val onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
    private val onDualBound: ((Double, BigFraction?) -> Unit)? = null,
) : NumericalSpatialPrimal(graph, driver, config, witnessChecker, solveContext, sink, extraPrimalProposals) {
    private val cpTrail = session?.let { cp ->
        BnbCpTrail(cp, rootCpLevel) { step -> applyBoundsToCp(cp, step.boundChanges) }
    }
    private val rootBoxes = Array(graph.numColumns) { graph.columns[it].numericalBox() }
    private val singleObjColumn: Int = run {
        val col = graph.singleObjectiveColumn()
        if (col >= 0 && graph.columns[col].kind == BnbColumnKind.REAL) col else -1
    }
    private val singleObjPositive: Boolean =
        singleObjColumn >= 0 && (graph.objective?.coefficients?.get(singleObjColumn) ?: 0.0) > 0.0
    private var dependedOnExternalCutoff: Boolean = false
    private val syncedBoxes = Array(graph.numColumns) { RealBox.ENTIRE }
    private val boxUndoPrevBoxes = ArrayList<RealBox>()
    private val emittedGuardedFlags = BooleanArray(graph.guardedRows.size)
    private val emittedGuardedList = IntArrayList()
    private val emittedGuardedDepths = IntArrayList()
    private val hasAnyToleranceSlack: Boolean =
        baseRowSources.any { it != null } ||
            graph.guardedRows.any { it.row.readsSlack } ||
            ((config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0) &&
                graph.ops.any { it.readsSlack })
    private val certifier = BnbDualBoundCertifier(
        solveContext = solveContext,
        numericalMode = true,
        sink = sink,
        objectiveConstant = 0L,
        retainCitations = hasAnyToleranceSlack,
        useContinuousNonIntegralBound = true,
        roundExactIntegralBound = false,
    )
    override val hasOperatorResidualSlack: Boolean =
        config.operatorResidualAbsTol > 0.0 || config.operatorResidualRelTol > 0.0
    override val strictBoundaryMargin: Double
        get() = spatialStrictBoundaryMargin(config.feasibilityTolerance)
    override val usesLazyMcCormick: Boolean = productOpCount > config.tuning.spatialLazyMcCormickThreshold
    private val operatorMonotonicity: Array<EstimatorNeed> by lazy(LazyThreadSafetyMode.NONE) {
        computeOperatorMonotonicity(graph, quadraticCuts.protectedProductColumns)
    }
    private val maxFbbtLpBound = graph.maxFbbtLpBound()
    private var yieldedNodeLp: BnbNode? = null
    private var lastPauseCallback: (() -> Boolean)? = null
    private var syncedDualBoundCap: Double = Double.POSITIVE_INFINITY
    private val capUndoDepths = IntArrayList()
    private val capUndoPrevCaps = ArrayList<Double>()
    private val opGlobalTangentsAdded = IntArray(graph.ops.size)
    private val opGlobalTangentAnchors = Array<ArrayList<Double>?>(graph.ops.size) { null }

    override val numericalMode: Boolean get() = true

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

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        if (config.optimalityTolerance == null && (!incumbent.isFinite() || !bound.isFinite())) {
            return false
        }
        return closesExactGap(incumbent, exactIncumbent, bound, exactBound, requireExact = false) { inc, bnd ->
            config.optimalityTolerance.closesGap(inc, bnd)
        }
    }

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (driver.hasPendingFloat(node) && (cpTrail == null || cpTrail.path.lastOrNull() === node)) {
            return BnbPropagationOutcome.Consistent(dualBoundCap = minOf(node.dualBoundCap, syncedDualBoundCap))
        }
        yieldedNodeLp = null
        lastPauseCallback = null

        val cp = session
        if (cpTrail != null) {
            when (cpTrail.syncTo(node, stop)) {
                true -> Unit
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            }
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }

        val syncOk = driver.syncTo(node, stop = stop)
        val lcaDepth = (driver.lastSharedNodes - 1).coerceAtLeast(0)
        popSyncedStateAbove(lcaDepth)
        syncOk.lpRejection(stop)?.let { return it }

        loadCurrentBoxes(cp)

        var syncDualBoundCap = minOf(node.dualBoundCap, syncedDualBoundCap)
        val extCut = if (!config.satisfactionOnly && node.depth > 0) externalCutoff() else Double.POSITIVE_INFINITY
        val effectiveCutoff = if (!config.satisfactionOnly && node.depth > 0) {
            minOf(bestLocalIncumbentObjective, extCut)
        } else {
            Double.POSITIVE_INFINITY
        }
        val preCutoffObjBox = if (singleObjColumn >= 0 && effectiveCutoff.isFinite()) {
            nodeBoxes[singleObjColumn]
        } else {
            null
        }
        val propResult = SpatialPropagator.propagateNumerical(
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

        // At non-root nodes, defer unfixed-operand envelope refreshes to `separateNodeCuts` so non-violated
        // or bound-pruned nodes preserve the live simplex LU factorization.
        val outcome = syncTightenedBoxes(stop, deferUnfixed = node.depth > 0, syncDualBoundCap)
        if (outcome !is BnbPropagationOutcome.Consistent) return outcome
        recordSyncedDualBoundCap(driver.solver.state.depth, syncDualBoundCap)
        if (outcome.boundChanges.isNotEmpty()) cpTrail?.retainPins()
        return outcome
    }

    private fun syncTightenedBoxes(
        stop: ExecutionControl,
        deferUnfixed: Boolean,
        dualBoundCap: Double,
    ): BnbPropagationOutcome {
        val extraBounds = collectTightenedBounds()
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

    override fun solveNodeLp(
        node: BnbNode,
        warm: Any?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        val warmBasis = warm as? Basis
        if (!driver.hasPendingFloat(node)) sink.lp.observeNodePass()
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
                        boxMidpointPrimal(),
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
        if (result.primal.size < graph.numColumns) return null
        val point = roundDiscreteAndRepair(result.primal, stop) ?: return null
        val accepted = tryWitness(point, null, stop) ?: return null
        return accepted.feasible(canCloseLeaf = false)
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? = driver.probeColumnFloat(
        column,
        floorValue,
        result.lpBasis,
        iterationLimit,
        stop,
        refutes = ::floatRayRefutesWithinTolerance,
        restartLimit = config.tuning.spatialNodeLpMaxRestarts,
    )

    override fun canSeparateMipAtRoot(): Boolean = hasDiscreteColumns && !hasAnyToleranceSlack

    override fun canRunRootBoundedObbt(): Boolean =
        config.tuning.spatialBoundedObbtMaxColumns > 0 && graph.ops.isNotEmpty() && graph.linearRows.isNotEmpty()

    @Suppress("CyclomaticComplexMethod", "ReturnCount")
    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        if (config.satisfactionOnly || graph.objective == null ||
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

    @Suppress("ReturnCount")
    override fun unresolvedOrRetryYieldedLp(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (!result.isFallback || yieldedNodeLp !== node || stop()) {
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

    // A coordinate open past the largest finite double leaves that end as its only point, and splitting the others
    // gives it no more. The box can still hold a real solution, so it stays unresolved.
    override fun opensPastFiniteValues(): Boolean = nodeBoxes.any {
        (it.lower >= Double.MAX_VALUE && it.upper == Double.POSITIVE_INFINITY) ||
            (it.upper <= -Double.MAX_VALUE && it.lower == Double.NEGATIVE_INFINITY)
    }

    override fun close() {
        certifier.clearCache()
        cpTrail?.clear()
        session?.releaseRetainedState()
        driver.close()
    }

    override fun hasViolatedUnfixedGuardedRow(primal: DoubleArray): Boolean {
        for (g in graph.guardedRows) {
            val box = nodeBoxes[g.activatorColumn]
            if (box.lower >= 0.5 || box.upper <= 0.5) continue
            val p = primal.getOrElse(g.activatorColumn) { 0.0 }
            if (!g.activeAt(p)) continue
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

    override fun violationTolerance(scale: Double): Double =
        spatialViolationTolerance(config.feasibilityTolerance) * maxOf(1.0, scale)

    override fun isColumnBounded(col: Int): Boolean = nodeBoxes[col].isBounded

    override fun selectRealColumnIn(
        count: Int,
        column: (Int) -> Int,
        primal: DoubleArray,
        onOpen: (Int) -> Boolean,
    ): Int {
        var bestCol = -1
        var bestScore = -1.0
        for (index in 0 until count) {
            val col = column(index)
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            if (!nodeBoxes[col].isBounded) {
                if (onOpen(col)) return -1
            } else {
                val score = boundedSplitScore(col, primal)
                if (score > bestScore) {
                    bestScore = score
                    bestCol = col
                }
            }
        }
        return bestCol
    }

    // NaN, which beats no score, when the box is too narrow to split.
    private fun boundedSplitScore(column: Int, primal: DoubleArray): Double {
        val box = nodeBoxes[column]
        val w = box.width
        if (w.isFinite() && w <= config.minBoxWidth(box.lower, box.upper)) return Double.NaN
        val pivot = chooseBoundedSplitPoint(box, primal.getOrElse(column) { box.midpoint() }) ?: return Double.NaN
        val ps = pseudocosts ?: return w
        val frac = boxFraction(box, pivot)
        return ps.score(ps.estimatedDownGain(column, frac), ps.estimatedUpGain(column, frac)) * w
    }

    override fun toIntegerBound(value: BigFraction, upper: Boolean, strict: Boolean): BigFraction {
        if (strict && value.isInteger) {
            return if (upper) value - BigFraction.ONE else value + BigFraction.ONE
        }
        val snapped = if (!value.isInteger) {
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

    override fun extraIntegerBounds(
        col: Int,
        tightenLower: (BigFraction) -> Unit,
        tightenUpper: (BigFraction) -> Unit,
    ) {
        val cp = session
        if (cp != null) {
            val spec = graph.columns[col]
            if (spec.kind == BnbColumnKind.BOOLEAN && spec.boolVarId >= 0) {
                when (cp.boolValue(spec.boolVarId)) {
                    true -> {
                        tightenLower(BigFraction.ONE)
                        tightenUpper(BigFraction.ONE)
                    }
                    false -> {
                        tightenLower(BigFraction.ZERO)
                        tightenUpper(BigFraction.ZERO)
                    }
                    null -> Unit
                }
            } else if (spec.kind == BnbColumnKind.INTEGER && spec.intVarId >= 0) {
                val dom = cp.intDomain(spec.intVarId)
                tightenLower(BigFraction.ofLong(dom.min))
                tightenUpper(BigFraction.ofLong(dom.max))
            }
        }
        val box = nodeBoxes[col]
        if (box.lower.isFinite()) {
            BigFraction.ofDouble(ceil(box.lower - config.integralityTolerance))?.let(tightenLower)
        }
        if (box.upper.isFinite()) {
            BigFraction.ofDouble(floor(box.upper + config.integralityTolerance))?.let(tightenUpper)
        }
    }

    override fun splitBoundedRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val box = nodeBoxes[col]
        return chooseBoundedSplitPoint(box, primal.getOrElse(col) { box.midpoint() })
            ?.let { pivot -> buildRealSplitBranch(node, col, pivot, primal.getOrElse(col) { pivot }) }
    }

    override fun splitOpenRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val lpValue = primal.getOrElse(col) { 0.0 }
        return chooseOpenSplitPoint(nodeBoxes[col], lpValue)?.let { buildRealSplitBranch(node, col, it, lpValue) }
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

    private fun buildRealSplitBranch(node: BnbNode, column: Int, pivot: Double, lpValue: Double): BnbBranch? {
        val exactPivot = BigFraction.ofDouble(pivot) ?: return null
        return buildExactRealSplitBranch(node, column, exactPivot, preferLeft = lpValue <= pivot)
    }

    private fun popSyncedStateAbove(lcaDepth: Int) {
        popBoxUndoAbove(lcaDepth) { col, last -> syncedBoxes[col] = boxUndoPrevBoxes.removeAt(last) }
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
            for (c in 0 until graph.numColumns) syncedBoxes[c] = nodeBoxes[c]
        } else {
            for (k in 0 until refreshedCols.size) {
                val c = refreshedCols[k]
                if (depth > 0) {
                    boxUndoDepths.add(depth)
                    boxUndoCols.add(c)
                    boxUndoPrevBoxes.add(syncedBoxes[c])
                }
                syncedBoxes[c] = nodeBoxes[c]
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
            if (shouldRefreshNumericalBox(syncedBoxes[c], nodeBoxes[c], minShrink)) cols.add(c)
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
    override fun buildNodeEstimatorRows(
        opMask: BooleanArray?,
        stop: ExecutionControl,
        deferUnfixed: Boolean,
    ): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        val rows = ArrayList<BnbLocalRow>()
        val isRoot = !emittedRootEstimators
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
            if (usesLazyMcCormick && op.operator == NonlinearOperator.Product) {
                val left = nodeBoxes[op.arguments[0]]
                val right = nodeBoxes[op.arguments[1]]
                if (!left.isPoint && !right.isPoint) continue
            }
            val need = if (op.operator == NonlinearOperator.Quotient) EstimatorNeed.BOTH else monotonicity[op.id]
            for (cut in numericalEstimators(op, anchor = null, stop)) {
                if (!cutMatchesNeed(need, cut)) continue
                numericalCutToLocalRow(op, cut, globalCut = isRoot, permanent = false)?.let(rows::add)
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
    override fun separateViolatedTangents(
        nodeDepth: Int,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>()
        val tol = spatialTangentViolationTolerance(config.feasibilityTolerance)
        val monotonicity = operatorMonotonicity
        val maxGlobal = config.tuning.spatialMaxGlobalTangents.toLong()
        val maxGlobalPerOp = config.tuning.spatialMaxGlobalTangentsPerOp
        val isRoot = nodeDepth == 0
        for (op in graph.ops) {
            if (stop()) break
            if (usesLazyMcCormick && op.operator == NonlinearOperator.Product) continue
            val need = if (op.operator == NonlinearOperator.Quotient) EstimatorNeed.BOTH else monotonicity[op.id]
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
                val isRootBoxConvex = !isUncondConvex && op.arguments.size == 1 && isRootBoxGlobalConvexCut(op, cut)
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
        return rows
    }

    private fun numericalEstimators(op: SpatialOpNode, anchor: DoubleArray?, stop: ExecutionControl) =
        NonlinearFunctionTable.estimatorsNumerical(
            op = op.operator,
            args = List(op.arguments.size) { nodeBoxes[op.arguments[it]] },
            image = nodeBoxes[op.result],
            anchor = anchor,
        ) { stop.charge(1L) }

    override fun separateQuadraticCutRows(
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
        bqpSeen: MutableSet<String>?,
        rltSeen: MutableSet<String>?,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>(maxCuts)
        quadraticCuts.separateNumerical(
            primal = primal,
            boxes = nodeBoxes,
            feasibilityTolerance = solveContext.feasibilityTolerance,
            maxCuts = maxCuts,
            workLimit = workLimit,
            stop = stop,
            tuning = cutTuning,
            bqpSeenKeys = bqpSeen,
            rltSeenKeys = rltSeen,
            onBqpCut = { cut -> bqpCutToLocalRow(cut)?.let(rows::add) },
            onRltCut = { cut -> rltCutToLocalRow(cut, globalCut)?.let(rows::add) },
        )
        return rows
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
    override fun separateLazyMcCormickRows(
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

    @Suppress("CyclomaticComplexMethod", "LongMethod", "NestedBlockDepth", "ReturnCount")
    override fun runRootBoundedObbt(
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

    override fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        runFloatObbtBatch(intArrayOf(col), includeBounded = false, stop = stop)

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

    override fun findUnfixedGuardedActivatorBranch(node: BnbNode, primal: DoubleArray): BnbBranch? {
        if (graph.guardedRows.isEmpty()) return null
        for (g in graph.guardedRows) {
            val col = g.activatorColumn
            val box = nodeBoxes[col]
            if (box.lower < 0.5 && box.upper > 0.5) {
                val preferTrue = primal.getOrElse(col) { 0.5 } >= 0.5
                val children = splitInteger(
                    node, col, value = 0.5, floorValue = 0L,
                    downEstimate = Double.NaN, upEstimate = Double.NaN, preferUpper = preferTrue,
                )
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
            var loExact = lpBounds.lower?.number?.value
            var hiExact = lpBounds.upper?.number?.value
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
            nodeBoxes[c] = if (loExact != null && hiExact != null && loExact > hiExact) {
                RealBox.EMPTY
            } else {
                RealBox(
                    loExact?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
                    hiExact?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
                )
            }
        }
    }

    override fun tightenedLower(col: Int): BigFraction? {
        var nextLo = nodeBoxes[col].lower.takeIf {
            it.isFinite() && abs(it) <= maxFbbtLpBound
        }?.let { BigFraction.ofDouble(it) }
        val cp = session
        if (cp != null) {
            val spec = graph.columns[col]
            if (spec.kind == BnbColumnKind.INTEGER && spec.intVarId >= 0) {
                val dLo = BigFraction.ofLong(cp.intDomain(spec.intVarId).min)
                if (nextLo == null || dLo > nextLo) nextLo = dLo
            }
        }
        return nextLo
    }

    override fun tightenedUpper(col: Int): BigFraction? {
        var nextHi = nodeBoxes[col].upper.takeIf {
            it.isFinite() && abs(it) <= maxFbbtLpBound
        }?.let { BigFraction.ofDouble(it) }
        val cp = session
        if (cp != null) {
            val spec = graph.columns[col]
            if (spec.kind == BnbColumnKind.INTEGER && spec.intVarId >= 0) {
                val dHi = BigFraction.ofLong(cp.intDomain(spec.intVarId).max)
                if (nextHi == null || dHi < nextHi) nextHi = dHi
            }
        }
        return nextHi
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
        val stoppedBound = if (floatRes != null && floatRes.duals.isNotEmpty()) {
            certifier.computeNumericalDualBound(driver.solver.state.ownerWorkingModel(), floatRes, stop)
        } else {
            Double.NEGATIVE_INFINITY
        }
        val bound = maxOf(node.dualBound, graph.objectiveLowerBound(nodeBoxes), stoppedBound)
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

    companion object {
        @Suppress("LongParameterList")
        fun open(
            graph: SpatialExpressionGraph,
            config: SpatialBnbConfig,
            witnessChecker: SpatialWitnessChecker,
            solveContext: LpSolveContext = LpSolveContext.finite(
                true, simplexToleranceFor(config.feasibilityTolerance), tuning = config.lpEngineTuning,
            ),
            sink: SolveStatsSink = SolveStatsSink("spatial-bnb", LpRoute.NODE),
            session: PropagationSession? = null,
            rootCpLevel: Int = 0,
            checkUnboundedRay: ((DoubleArray, DoubleArray, ExecutionControl) -> Any?)? = null,
            extraPrimalProposals: ((DoubleArray, ExecutionControl) -> List<DoubleArray>)? = null,
            externalCutoff: () -> Double = { Double.POSITIVE_INFINITY },
            externalExactCutoff: () -> BigFraction? = { null },
            onIncumbent: ((Double, BigFraction?, Any) -> Unit)? = null,
            onDualBound: ((Double, BigFraction?) -> Unit)? = null,
            stop: ExecutionControl = ExecutionControl.Never,
        ): NumericalSpatialBnbAdapter? {
            val base = graph.buildBaseLpModelWithRows() ?: return null
            val driver = BnbNodeLpDriver.open(base.model, solveContext, stop, config.tuning)
            return NumericalSpatialBnbAdapter(
                graph = graph,
                driver = driver,
                config = config,
                witnessChecker = witnessChecker,
                solveContext = solveContext,
                sink = sink,
                baseRowSources = base.rowSources,
                session = session,
                rootCpLevel = rootCpLevel,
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
