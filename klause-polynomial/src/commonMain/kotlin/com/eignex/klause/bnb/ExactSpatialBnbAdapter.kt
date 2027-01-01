package com.eignex.klause.bnb

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.DEFAULT_EXACT_TERMS
import com.eignex.klause.arithmetic.nonlinear.ExactBox
import com.eignex.klause.arithmetic.nonlinear.ExactLinearCut
import com.eignex.klause.arithmetic.nonlinear.ExactNonlinearTable
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.arithmetic.nonlinear.RealBox
import com.eignex.klause.ir.nonlinear.NonlinearOperator
import com.eignex.klause.ir.nonlinear.isTranscendental
import com.eignex.klause.lp.bnb.BnbDualBoundCertifier
import com.eignex.klause.lp.bnb.BnbNodeLpDriver
import com.eignex.klause.lp.bnb.solveExactNodeLp
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ExactRltLane
import com.eignex.klause.lp.cut.RltLane
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.SIMPLEX_FEASIBILITY_TOLERANCE
import com.eignex.klause.lp.engine.Sense
import com.eignex.klause.lp.engine.lpIntegralityTolerance
import com.eignex.klause.lp.engine.solve
import com.eignex.klause.lp.lp
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.stats.LpRoute
import com.eignex.klause.stats.SolveStatsSink
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.numeric.toOutwardLowerDouble
import com.eignex.klause.util.numeric.toOutwardUpperDouble
import com.eignex.klause.util.rows.addTerm
import com.eignex.klause.util.work.ArithmeticResourceLimit
import com.eignex.util.collections.MutableIntObjectMap
import com.eignex.util.numbers.BigFraction

private val EXACT_HALF = BigFraction.ofLong(2L).reciprocal()

@InternalKlauseApi
data class ExactSpatialBnbConfig(
    val satisfactionOnly: Boolean = false,
    val discreteSource: Boolean = false,
    val integralityTolerance: Double = lpIntegralityTolerance(SIMPLEX_FEASIBILITY_TOLERANCE),
    val maxTangentRoundsPerNode: Int = 3,
    val maxObbtColumnsPerNode: Int = 8,
    // Taylor truncation order for exact enclosures (fewer terms yield wider sound enclosures).
    val exactTerms: Int = DEFAULT_EXACT_TERMS,
    val pointOnlyTranscendentalFbbt: Boolean = false,
    val lazyTranscendentalEstimators: Boolean = false,
    val tuning: BnbTuning = BnbTuning.DEFAULT,
    val lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    val cutTuning: CutTuning = CutTuning.DEFAULT,
)

// Certified exact optimization-based bound tightening (OBBT) probes over `BnbNodeLpDriver`,
// restoring the driver's original objective in `finally`.
internal object ExactSpatialObbtProber {
    @Suppress("ReturnCount")
    fun probeBound(
        driver: BnbNodeLpDriver,
        col: Int,
        upper: Boolean,
        stop: ExecutionControl,
        onQuery: () -> Unit = {},
        onRefutation: () -> Unit = {},
    ): Pair<Boolean, BigFraction?> {
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val numVars = solver.state.model.numVars
        val zero = ExactLpNumber.of(0L)
        val sign = if (upper) ExactLpNumber.of(-1L) else ExactLpNumber.of(1L)
        val probeObj = ExactLpObjective(List(numVars) { if (it == col) sign else zero }, sense = Sense.MINIMIZE)
        return try {
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            onQuery()
            val certified = solver.solve(
                warm = null,
                token = stop,
                claim = LpClaim.BOUND,
                completeUnbounded = false,
            )
            stop.charge(maxOf(1L, solver.lastMetrics.pivots.toLong()))
            if (certified?.verdict == LpVerdict.INFEASIBLE) {
                onRefutation()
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

    @Suppress("ReturnCount")
    fun runOnColumn(
        driver: BnbNodeLpDriver,
        col: Int,
        exactBox: ExactBox,
        fitsLp: (BigFraction) -> Boolean,
        stop: ExecutionControl,
        onQuery: () -> Unit = {},
        onRefutation: () -> Unit = {},
    ): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>(2)

        fun closeSide(upper: Boolean): Boolean {
            val (inf, bound) = probeBound(driver, col, upper, stop, onQuery, onRefutation)
            if (inf) return false
            if (bound != null && fitsLp(bound)) {
                changes.add(BnbBoundChange(col, upper, bound))
            }
            return true
        }
        if (exactBox.lower == null && !closeSide(upper = false)) return null
        if (exactBox.upper == null && !stop() && !closeSide(upper = true)) return null
        return changes
    }
}

// Certified rational exact spatial branch-and-bound adapter over a SpatialExpressionGraph.
@Suppress("LongParameterList", "TooManyFunctions")
@InternalKlauseApi
class ExactSpatialBnbAdapter(
    graph: SpatialExpressionGraph,
    driver: BnbNodeLpDriver,
    val config: ExactSpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    solveContext: LpSolveContext,
    sink: SolveStatsSink,
    private val exactArithmetic: ExactRationalArithmetic,
) : SpatialBnbAdapterBase(
    graph = graph,
    driver = driver,
    witnessChecker = witnessChecker,
    solveContext = solveContext,
    sink = sink,
    satisfactionOnly = config.satisfactionOnly,
    discreteSource = config.discreteSource,
    integralityTolerance = config.integralityTolerance,
    maxTangentRoundsPerNode = config.maxTangentRoundsPerNode,
    maxObbtColumnsPerNode = config.maxObbtColumnsPerNode,
    tuning = config.tuning,
    cutTuning = config.cutTuning,
) {
    private val nodeExactBoxes = Array(graph.numColumns) { graph.columns[it].exactBox() }
    private val estimatorBoxes = EstimatorBoxes(nodeExactBoxes)
    private var preCutWitness: BnbIncumbentCheck.Feasible? = null
    private val exactCutAnchorMaxBits = config.tuning.spatialExactCutAnchorMaxBits
    private val exactRoundingBits = config.tuning.spatialExactRoundingBits
    private val certifier = BnbDualBoundCertifier(
        solveContext = solveContext,
        numericalMode = false,
        sink = sink,
        objectiveConstant = 0L,
        retainCitations = false,
        useContinuousNonIntegralBound = true,
        roundExactIntegralBound = false,
    )

    override val numericalMode: Boolean get() = false

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean = closesExactGap(incumbent, exactIncumbent, bound, exactBound, requireExact = true) { inc, bnd ->
        bnd >= inc
    }

    override fun exactPrimalOf(result: BnbNodeLpResult.Optimal): List<BigFraction>? =
        (result.exactEvidence as? CertifiedLpResult)?.witness?.primal?.takeIf { it.size >= graph.numColumns }

    override fun takePreCutWitness(): BnbIncumbentCheck.Feasible? = preCutWitness.also { preCutWitness = null }

    fun currentExactBox(col: Int): ExactBox = nodeExactBoxes[col]

    fun currentExactMidpoint(count: Int): List<BigFraction>? {
        val out = ArrayList<BigFraction>(count)
        for (c in 0 until count) {
            val box = nodeExactBoxes[c]
            val lo = box.lower ?: return null
            val hi = box.upper ?: return null
            out.add((lo + hi) * EXACT_HALF)
        }
        return out
    }

    fun probeExactBound(col: Int, upper: Boolean, stop: ExecutionControl): Pair<Boolean, BigFraction?> =
        ExactSpatialObbtProber.probeBound(
            driver = driver,
            col = col,
            upper = upper,
            stop = stop,
            onQuery = { lpQueries++ },
            onRefutation = { lpRefutations++ },
        )

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        preCutWitness = null

        val syncOk = driver.syncTo(node, stop = stop)
        val lcaDepth = (driver.lastSharedNodes - 1).coerceAtLeast(0)
        estimatorBoxes.popAbove(lcaDepth)
        syncOk.lpRejection(stop)?.let { return it }

        loadCurrentBoxes()

        val propResult = ExactSpatialPropagator.propagate(
            graph = graph,
            boxes = nodeExactBoxes,
            arithmetic = exactArithmetic,
            terms = config.exactTerms,
            pointOnlyTranscendentalOps = config.pointOnlyTranscendentalFbbt,
            stop = stop,
            tuning = config.tuning,
        )
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        if (propResult is SpatialPropagationResult.Conflict) {
            fbbtConflicts++
            lastConflictColumn = propResult.column
            return BnbPropagationOutcome.Infeasible()
        }

        for (c in 0 until graph.numColumns) {
            nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
        }

        val extraBounds = collectTightenedBounds()
        if (extraBounds.isNotEmpty()) {
            driver.applyNodeEdits(extraBounds, emptyList(), stop).lpRejection(stop)?.let { return it }
        }
        val refreshedCols = estimatorBoxes.refreshedColumns { old, next -> old != next }
        val estimatorRows = buildIncrementalEstimatorRows(refreshedCols, stop)
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (estimatorRows.isNotEmpty()) {
            driver.applyNodeEdits(emptyList(), estimatorRows, stop).lpRejection(stop)?.let { return it }
        }
        estimatorBoxes.commit(driver.solver.state.depth, refreshedCols)
        return BnbPropagationOutcome.Consistent(extraBounds, estimatorRows, node.dualBoundCap)
    }

    override fun solveNodeLp(
        node: BnbNode,
        warm: Any?,
        stop: ExecutionControl,
        shouldPause: () -> Boolean,
    ): BnbNodeLpResult {
        sink.lp.observeNodePass()
        sink.lp.observeSolve()
        return solveExactNodeLp(
            driver = driver,
            certifier = certifier,
            node = node,
            warm = warm as? Basis,
            numColumns = numColumns,
            claim = if (config.satisfactionOnly) LpClaim.FEASIBLE_COMPLETION else LpClaim.ATTAINED_OPTIMUM,
            sink = sink,
            stop = stop.includingStop(ExecutionControl { shouldPause() }),
            onQuery = { lpQueries++ },
            onRefutation = { lpRefutations++ },
            fallback = { res, iters ->
                BnbNodeLpResult.Optimal(
                    objective = node.dualBound,
                    certifiedBound = node.dualBound,
                    exactBound = node.exactDualBound,
                    primal = res?.primal ?: DoubleArray(0),
                    duals = DoubleArray(0),
                    basis = res?.basis ?: node.warmBasis,
                    iterations = iters,
                    isFallback = true,
                )
            },
        )
    }

    // In exact satisfaction mode, an initial LP point that is already a witness needs no cuts.
    override fun checkPreCutWitness(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): Boolean {
        if (!config.satisfactionOnly) return false
        val exactPrimal = exactPrimalOf(initial) ?: return false
        if (!inspectDiscreteFractionality(initial.primal).allIntegral) return false
        val accepted = tryWitness(initial.primal, exactPrimal, stop) ?: return false
        preCutWitness = buildFeasibleOutcome(node, accepted, initial, isExactPoint = true)
        return true
    }

    override fun close() {
        certifier.clearCache()
        driver.close()
    }

    @Suppress("ReturnCount")
    override fun tryIntegralPrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        fun tryPoint(pt: DoubleArray, exact: List<BigFraction>? = null): BnbIncumbentCheck.Feasible? =
            tryWitness(pt, exact, stop)?.let { buildFeasibleOutcome(node, it, lpResult, isExactPoint = exact != null) }

        tryPoint(primal, exactPrimal)?.let { return it }
        val repaired = graph.repairForwardNumerical(primal, stop)
        tryPoint(repaired)?.let { return it }
        nudgeOffStrictBoundaries(primal)?.let { nudged ->
            tryPoint(nudged)?.let { return it }
            tryPoint(graph.repairForwardNumerical(nudged, stop))?.let { return it }
        }
        return null
    }

    override fun tryFractionalDiscretePrimalCandidates(
        node: BnbNode,
        primal: DoubleArray,
        lpResult: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck.Feasible? {
        val rounded = roundDiscreteAndRepair(primal, stop) ?: return null
        return tryWitness(rounded, null, stop)?.let { buildFeasibleOutcome(node, it, lpResult, isExactPoint = false) }
    }

    override fun violationTolerance(scale: Double): Double = 0.0

    override fun isColumnBounded(col: Int): Boolean = nodeExactBoxes[col].isBounded

    private fun exactBoundedWidth(col: Int): BigFraction? {
        val exBox = nodeExactBoxes[col]
        val lo = exBox.lower
        val hi = exBox.upper
        return if (lo != null && hi != null && lo < hi) hi - lo else null
    }

    override fun selectRealColumnIn(
        count: Int,
        column: (Int) -> Int,
        primal: DoubleArray,
        onOpen: (Int) -> Boolean,
    ): Int {
        var bestCol = -1
        var bestWidth: BigFraction? = null
        for (index in 0 until count) {
            val col = column(index)
            if (!graph.isNonlinearArgument[col] || graph.columns[col].kind != BnbColumnKind.REAL) continue
            if (!nodeExactBoxes[col].isBounded) {
                if (onOpen(col)) return -1
            } else {
                val width = exactBoundedWidth(col) ?: continue
                if (bestWidth == null || width > bestWidth) {
                    bestWidth = width
                    bestCol = col
                }
            }
        }
        return bestCol
    }

    override fun extraIntegerBounds(
        col: Int,
        tightenLower: (BigFraction) -> Unit,
        tightenUpper: (BigFraction) -> Unit,
    ) {
        val exBox = nodeExactBoxes[col]
        exBox.lower?.let(tightenLower)
        exBox.upper?.let(tightenUpper)
    }

    override fun splitBoundedRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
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

    override fun splitOpenRealColumn(node: BnbNode, col: Int, primal: DoubleArray): BnbBranch? {
        val lpValue = primal.getOrElse(col) { 0.0 }
        val exBox = nodeExactBoxes[col]
        val exLo = exBox.lower
        val exHi = exBox.upper
        val candidate = chooseOpenSplitPoint(nodeBoxes[col], lpValue)
            ?.let { BigFraction.ofDouble(it) }
            ?.takeIf { (exLo == null || it > exLo) && (exHi == null || it < exHi) }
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

    override fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        ExactSpatialObbtProber.runOnColumn(
            driver = driver,
            col = col,
            exactBox = nodeExactBoxes[col],
            fitsLp = { it.fitsSpatialLp() },
            stop = stop,
            onQuery = { lpQueries++ },
            onRefutation = { lpRefutations++ },
        )

    @Suppress("NestedBlockDepth")
    override fun buildNodeEstimatorRows(
        opMask: BooleanArray?,
        stop: ExecutionControl,
        deferUnfixed: Boolean,
    ): List<BnbLocalRow> {
        if (graph.ops.isEmpty()) return emptyList()
        val rows = ArrayList<BnbLocalRow>()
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
            for (cut in exactEstimators(op, argBoxes, anchor = null)) {
                exactCutToLocalRow(op, cut)?.let {
                    rows.add(it)
                    initialEstimatorCutsAdded++
                }
            }
        }
        return rows
    }

    override fun separateViolatedTangents(
        nodeDepth: Int,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    ): List<BnbLocalRow> {
        val rows = ArrayList<BnbLocalRow>()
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
                List(op.arguments.size) { k -> roundAnchorForExactCut(rawAnchor[k], argBoxes[k]) }
            } else {
                rawAnchor
            }
            val yVal = pt[op.result]
            for (cut in exactEstimators(op, argBoxes, anchor)) {
                if (cut.residual(rawAnchor, yVal).signum() > 0) {
                    exactCutToLocalRow(op, cut)?.let(rows::add)
                }
            }
        }
        return rows
    }

    // Empty when the operator needs more arithmetic than its limits allow.
    private fun exactEstimators(
        op: SpatialOpNode,
        argBoxes: List<ExactBox>,
        anchor: List<BigFraction>?,
    ): List<ExactLinearCut> = try {
        ExactNonlinearTable.estimators(
            op = op.operator,
            args = argBoxes,
            image = nodeExactBoxes[op.result],
            anchor = anchor,
            arithmetic = exactArithmetic,
            terms = config.exactTerms,
        )
    } catch (_: ArithmeticResourceLimit) {
        emptyList()
    }

    override fun rltTarget(primal: DoubleArray, stop: ExecutionControl): Pair<RltSystem, RltLane> {
        val cuts = quadraticCuts
        val canonical = cuts.canonicalColumns
        val lo = arrayOfNulls<BigFraction>(canonical.size)
        val hi = arrayOfNulls<BigFraction>(canonical.size)
        for (c in canonical.indices) {
            val rep = canonical[c]
            val lower = nodeExactBoxes[c].lower
            val upper = nodeExactBoxes[c].upper
            if (lower != null && (lo[rep] == null || lower > lo[rep]!!)) lo[rep] = lower
            if (upper != null && (hi[rep] == null || upper < hi[rep]!!)) hi[rep] = upper
        }
        return cuts.exactSystem to ExactRltLane(primal, lo, hi, cuts.binaryColumns, maxLpBits, cutTuning)
    }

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

    private fun freeExactTranscendentalCut(op: NonlinearOperator): ExactLinearCut? = when (op) {
        NonlinearOperator.Exp ->
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.ONE), BigFraction.MINUS_ONE, BigFraction.MINUS_ONE)
        NonlinearOperator.Log ->
            ExactLinearCut(intArrayOf(0), listOf(BigFraction.MINUS_ONE), BigFraction.ONE, BigFraction.MINUS_ONE)
        else -> null
    }

    private fun roundAnchorForExactCut(value: BigFraction, box: ExactBox): BigFraction {
        if (value.maxBitLength() <= exactCutAnchorMaxBits) return value
        val scale = BigFraction.ofLong(1L shl exactRoundingBits)
        val scaled = exactArithmetic.multiply(value.negated(), scale)
        val rounded = exactArithmetic.divide(scaled.ceil().negated(), scale)
        val lo = box.lower
        val hi = box.upper
        return when {
            lo != null && rounded < lo -> lo
            hi != null && rounded > hi -> hi
            else -> rounded
        }
    }

    private fun loadCurrentBoxes() {
        val stateModel = driver.solver.state.model
        for (c in 0 until graph.numColumns) {
            val lpBounds = stateModel.column(c).bounds
            nodeExactBoxes[c] = ExactBox(lpBounds.lower?.number?.value, lpBounds.upper?.number?.value)
            nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
        }
    }

    override fun tightenedLower(col: Int): BigFraction? = nodeExactBoxes[col].lower

    override fun tightenedUpper(col: Int): BigFraction? = nodeExactBoxes[col].upper

    private fun exactBoxToRealBox(box: ExactBox): RealBox = if (box.isEmpty) RealBox.EMPTY else RealBox(
        box.lower?.toOutwardLowerDouble() ?: Double.NEGATIVE_INFINITY,
        box.upper?.toOutwardUpperDouble() ?: Double.POSITIVE_INFINITY,
    )

    @InternalKlauseApi
    companion object {
        @Suppress("LongParameterList")
        fun open(
            graph: SpatialExpressionGraph,
            config: ExactSpatialBnbConfig,
            witnessChecker: SpatialWitnessChecker,
            exactArithmetic: ExactRationalArithmetic,
            solveContext: LpSolveContext = LpSolveContext.Production.copy(tuning = config.lpEngineTuning),
            sink: SolveStatsSink = SolveStatsSink("spatial-bnb", LpRoute.NODE),
            stop: ExecutionControl = ExecutionControl.Never,
        ): ExactSpatialBnbAdapter? {
            val base = graph.buildBaseLpModelWithRows() ?: return null
            val driver = BnbNodeLpDriver.open(base.model, solveContext, stop, config.tuning)
            return ExactSpatialBnbAdapter(
                graph = graph,
                driver = driver,
                config = config,
                witnessChecker = witnessChecker,
                solveContext = solveContext,
                sink = sink,
                exactArithmetic = exactArithmetic,
            )
        }
    }
}
