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
import com.eignex.klause.lp.bnb.lpBasis
import com.eignex.klause.lp.bnb.solveExactNodeLp
import com.eignex.klause.lp.cut.BqpGraphBuilder
import com.eignex.klause.lp.cut.BqpProductGraph
import com.eignex.klause.lp.cut.CutTuning
import com.eignex.klause.lp.cut.ExactRltLane
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RltLinearRow
import com.eignex.klause.lp.cut.RltProductRep
import com.eignex.klause.lp.cut.RltSystem
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.CertifiedLpResult
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpEntry
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.lp.engine.LpScopedRow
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
@InternalKlauseApi
object ExactSpatialObbtProber {
    @Suppress("ReturnCount")
    fun probeBound(
        driver: BnbNodeLpDriver,
        col: Int,
        upper: Boolean,
        stop: ExecutionControl,
        onRefutation: () -> Unit = {},
    ): Pair<Boolean, BigFraction?> {
        val solver = driver.solver
        val originalObj = solver.state.model.objective
        val zero = ExactLpNumber.of(0L)
        val sign = ExactLpNumber.of(if (upper) -1L else 1L)
        val probeObj = ExactLpObjective(List(solver.state.model.numVars) {
            if (it ==
                col) sign else zero
        }, sense = Sense.MINIMIZE)
        return try {
            if (!solver.replaceObjective(probeObj, stop)) return false to null
            val certified = solver.solve(warm = null, token = stop, claim = LpClaim.BOUND, completeUnbounded = false)
            stop.charge(maxOf(1L, solver.lastMetrics.pivots.toLong()))
            if (certified?.verdict == LpVerdict.INFEASIBLE) {
                onRefutation()
                return true to null
            }
            val value = certified?.takeIf {
                it.verdict == LpVerdict.ATTAINED_OPTIMUM || it.verdict == LpVerdict.CERTIFIED_BOUND
            }?.bound?.value
            false to if (upper) value?.negated() else value
        } finally {
            solver.replaceObjective(originalObj, ExecutionControl.Never)
            driver.resetSyncTracking()
        }
    }

    fun runOnColumn(
        driver: BnbNodeLpDriver,
        col: Int,
        exactBox: ExactBox,
        fitsLp: (BigFraction) -> Boolean,
        stop: ExecutionControl,
        onRefutation: () -> Unit = {},
    ): List<BnbBoundChange>? {
        val changes = ArrayList<BnbBoundChange>(2)
        fun closeSide(upper: Boolean): Boolean {
            val (inf, bound) = probeBound(driver, col, upper, stop, onRefutation)
            if (inf) return false
            if (bound != null && fitsLp(bound)) changes.add(BnbBoundChange(col, upper, bound))
            return true
        }
        if (exactBox.lower == null && !closeSide(false)) return null
        if (exactBox.upper == null && !stop() && !closeSide(true)) return null
        return changes
    }
}

// Certified rational exact spatial branch-and-bound adapter over a SpatialExpressionGraph.
@Suppress("LongParameterList", "TooManyFunctions")
@InternalKlauseApi
class ExactSpatialBnbAdapter(
    graph: SpatialExpressionGraph,
    val driver: BnbNodeLpDriver,
    val config: ExactSpatialBnbConfig,
    witnessChecker: SpatialWitnessChecker,
    private val solveContext: LpSolveContext,
    private val sink: SolveStatsSink,
    private val exactArithmetic: ExactRationalArithmetic,
) : SpatialBnbAdapterBase(
    graph = graph,
    witnessChecker = witnessChecker,
    satisfactionOnly = config.satisfactionOnly,
    discreteSource = config.discreteSource,
    integralityTolerance = config.integralityTolerance,
    maxTangentRoundsPerNode = config.maxTangentRoundsPerNode,
    maxObbtColumnsPerNode = config.maxObbtColumnsPerNode,
    tuning = config.tuning,
    cutLimits = SpatialCutLimits(
        defaultRootCutRounds = config.cutTuning.defaultRootCutRounds,
        maxRootCuts = config.cutTuning.maxRootCuts,
        maxRootCutsPerRound = config.cutTuning.maxRootCutsPerRound,
        rootCutRoundWorkLimit = config.cutTuning.rootCutRoundWorkLimit,
        cutTailingOffRelative = config.cutTuning.cutTailingOffRelative,
    ),
) {
    private var nextLocalRowId = driver.solver.state.rows.lastId + 100_000L
    private class ExactQuadraticState(
        val meta: SpatialQuadraticMeta,
        val bqpGraph: BqpProductGraph,
        val rltSystem: RltSystem,
    )
    private val quadraticState by lazy(LazyThreadSafetyMode.NONE) {
        val bqp = BqpGraphBuilder()
        val products = ArrayList<RltProductRep>()
        val rows = ArrayList<RltLinearRow>()
        val meta = extractQuadraticStructure(
            graph, hasOperatorSlack = false,
            onBqp = { a, b, r -> bqp.add(a, b, r) },
            onProduct = { a, b, r -> products.add(RltProductRep(a, b, r)) },
            onRow = { cols, coeffs, coeffBoxes, exactCoeffs, rhs, rhsBox, exactRhs, readsSlack, source ->
                rows.add(
                    RltLinearRow(
                        cols = cols, coeffs = coeffs, rhs = rhs, coeffBoxes = coeffBoxes, rhsBox = rhsBox,
                        exactCoeffs = exactCoeffs, exactRhs = exactRhs, readsSlack = readsSlack, rowSource = source,
                    ),
                )
            },
        )
        ExactQuadraticState(meta, bqp.build(), RltSystem(meta.canonical.size, rows, products))
    }
    override val hasQuadraticStructure: Boolean get() = quadraticState.meta.hasStructure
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
        ExactSpatialObbtProber.probeBound(driver, col, upper, stop) { lpRefutations++ }

    override fun lpColumnBounds(
        col: Int,
        onLower: (BigFraction, Boolean) -> Unit,
        onUpper: (BigFraction, Boolean) -> Unit,
    ) {
        val b = driver.solver.state.model.column(col).bounds
        b.lower?.let { onLower(it.number.value, it.strict) }
        b.upper?.let { onUpper(it.number.value, it.strict) }
    }

    override fun appendNodeCutRows(cuts: List<BnbLocalRow>, iterations: Int, stop: ExecutionControl): BnbNodeLpResult? {
        driver.applyNodeEdits(emptyList(), cuts, stop).lpRejection(stop)
            ?.let { return it.toRejectedLp(exactCertified = true, iterations) }
        sink.lp.observeCuts(cuts.size)
        return null
    }

    @Suppress("ReturnCount")
    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        preCutWitness = null

        val syncOk = driver.syncTo(node, stop = stop)
        val lcaDepth = (driver.lastSharedNodes - 1).coerceAtLeast(0)
        estimatorBoxes.popAbove(lcaDepth)
        syncOk.lpRejection(stop)?.let { return it }

        loadCurrentBoxes()

        val propResult = SpatialPropagator.propagateExact(
            graph = graph,
            boxes = nodeExactBoxes,
            arithmetic = exactArithmetic,
            terms = config.exactTerms,
            pointOnlyTranscendentalOps = config.pointOnlyTranscendentalFbbt,
            stop = stop,
            tuning = config.tuning,
        )
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)

        if (propResult is SpatialPropagationResult.Conflict) return recordFbbtConflict(propResult.column)

        for (c in 0 until graph.numColumns) nodeBoxes[c] = exactBoxToRealBox(nodeExactBoxes[c])
        return finishBoxSync(
            stop = stop,
            deferUnfixed = false,
            dualBoundCap = node.dualBoundCap,
            applyBounds = {
                if (it.isEmpty()) null else driver.applyNodeEdits(it, emptyList(), stop).lpRejection(stop)
            },
            refreshedCols = { estimatorBoxes.refreshedColumns { old, next -> old != next } },
            applyRows = { driver.applyNodeEdits(emptyList(), it, stop).lpRejection(stop) },
            commit = { estimatorBoxes.commit(driver.solver.state.depth, it) },
        )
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

    override fun isBetterBoundedColumn(candidate: Int, best: Int, primal: DoubleArray): Boolean {
        val width = exactBoundedWidth(candidate) ?: return false
        return best < 0 || width > checkNotNull(exactBoundedWidth(best))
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

    private fun chooseExactOpenSplitPoint(box: ExactBox): BigFraction? = when {
        box.lower == null && box.upper == null -> BigFraction.ZERO
        box.lower == null -> box.upper!!.let { hi ->
            if (hi.signum() > 0) BigFraction.ZERO else hi - maxOf(hi.negated(), BigFraction.ONE)
        }
        box.upper == null -> box.lower!!.let { lo ->
            if (lo.signum() < 0) BigFraction.ZERO else lo + maxOf(lo, BigFraction.ONE)
        }
        else -> null
    }

    override fun probeColumnObbt(col: Int, stop: ExecutionControl): List<BnbBoundChange>? =
        ExactSpatialObbtProber.runOnColumn(driver, col, nodeExactBoxes[col], { it.fitsSpatialLp() }, stop) {
            lpRefutations++
        }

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
                    exactCutToLocalRow(op, freeCut)?.let(rows::add)
                }
                continue
            }
            val argBoxes = List(op.arguments.size) { nodeExactBoxes[op.arguments[it]] }
            for (cut in exactEstimators(op, argBoxes, anchor = null)) {
                exactCutToLocalRow(op, cut)?.let(rows::add)
            }
        }
        return rows
    }

    override fun separateViolatedTangents(
        rows: MutableList<BnbLocalRow>,
        nodeDepth: Int,
        primal: DoubleArray,
        exactPrimal: List<BigFraction>?,
        stop: ExecutionControl,
    ) {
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

    @Suppress("NestedBlockDepth")
    override fun separateQuadraticCutRows(
        rows: MutableList<BnbLocalRow>,
        primal: DoubleArray,
        globalCut: Boolean,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
    ) {
        val state = quadraticState
        splitQuadraticCutBudget(
            hasBqp = !state.bqpGraph.isEmpty,
            hasRlt = state.meta.hasRlt,
            maxCuts = maxCuts,
            workLimit = workLimit,
            stop = stop,
            runBqp = { cap, budget, onWork ->
                state.bqpGraph.separate(
                    primal, solveContext.feasibilityTolerance, cap, budget, stop, onWork, config.cutTuning,
                    if (globalCut) rootBqpSeen else null,
                ).onEach { cut ->
                    if (cut.columns.isNotEmpty()) {
                        val terms = List(cut.columns.size) { i ->
                            cut.columns[i] to
                                ExactLpNumber.of(cut.coefficients[i])
                        }
                        val perm = globalTangentsAdded < tuning.spatialMaxGlobalTangents.toLong()
                        if (perm) globalTangentsAdded++
                        val row = scopedRow(terms, ExactLpNumber.of(cut.rhs), strict = false, global = true)
                        rows.add(BnbLocalRow(row, permanent = perm))
                    }
                }.size
            },
            runRlt = { cap, budget ->
                val canonical = state.meta.canonical
                val lo = arrayOfNulls<BigFraction>(canonical.size)
                val hi = arrayOfNulls<BigFraction>(canonical.size)
                for (c in canonical.indices) {
                    val rep = canonical[c]
                    nodeExactBoxes[c].lower?.let { if (lo[rep] == null || it > lo[rep]!!) lo[rep] = it }
                    nodeExactBoxes[c].upper?.let { if (hi[rep] == null || it < hi[rep]!!) hi[rep] = it }
                }
                val lane = ExactRltLane(primal, lo, hi, state.meta.isBinary, maxLpBits, config.cutTuning)
                val seen = if (globalCut) rootRltSeen else null
                for (cut in state.rltSystem.separate(lane, cap, budget, stop, seenKeys = seen)) {
                    val exactCoeffs = cut.exactCoefficients ?: continue
                    val rhs = cut.exactRhs?.takeIf { it.fitsSpatialLp() } ?: continue
                    if (cut.columns.isEmpty() || exactCoeffs.any { !it.fitsSpatialLp() }) continue
                    val terms = List(cut.columns.size) { i -> cut.columns[i] to ExactLpNumber.of(exactCoeffs[i]) }
                    rows.add(BnbLocalRow(scopedRow(terms, ExactLpNumber.of(rhs), strict = false, global = globalCut)))
                }
            },
        )
    }

    override fun separateMipRootCutRows(
        rows: MutableList<BnbLocalRow>,
        res: BnbNodeLpResult.Optimal,
        maxCuts: Int,
        workLimit: Long,
        stop: ExecutionControl,
    ) {
        if (stop()) return
        for (cut in ModelCutSeparator.separate(
            driver.solver.state.model, driver.solver.state.ownerWorkingModel(), res.lpBasis, res.primal,
            numericalMode = false, globalBoundsOnly = true, maxCuts = maxCuts, workLimit = workLimit,
            stop = stop, feasibilityTolerance = solveContext.feasibilityTolerance, tuning = config.cutTuning,
        )) {
            rows.add(BnbLocalRow(cut.toScopedRow(nextLocalRowId++), permanent = cut.global))
        }
    }

    private fun scopedRow(
        terms: List<Pair<Int, ExactLpNumber>>,
        rhs: ExactLpNumber,
        strict: Boolean,
        global: Boolean = false,
    ): LpScopedRow = LpScopedRow(
        nextLocalRowId++, terms, rhs,
        ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L), strict)), integral = false),
        ExactLpRow(global = global, strict = strict),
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
        val terms = sortedLpTerms(merged) { col, v -> col to ExactLpNumber.of(v) } ?: return null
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
        val rounded = roundExactDyadic(value, upper = false, exactArithmetic, exactCutAnchorMaxBits, exactRoundingBits)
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
            val model = buildExactBaseLpModel(graph) ?: return null
            val driver = BnbNodeLpDriver.open(model, solveContext, stop, config.tuning)
            return ExactSpatialBnbAdapter(graph, driver, config, witnessChecker, solveContext, sink, exactArithmetic)
        }

        private fun buildExactBaseLpModel(graph: SpatialExpressionGraph): ExactLpModel? {
            val n = graph.columns.size
            if (n == 0) return null
            val colBuilders = Array(n) { ArrayList<ExactLpEntry>() }
            val rhsList = ArrayList<ExactLpNumber>()
            val rowMeta = ArrayList<ExactLpRow>()
            val slackCols = ArrayList<ExactLpColumn>()
            val zero = ExactLpNumber.of(0L)
            val zeroSide = ExactLpSide(zero)
            val ok = graph.forEachBaseLpRow { cols, coeffs, rhs, rangeUpper, strict, freeSlack, _ ->
                val rowIdx = rhsList.size
                for (i in cols.indices) colBuilders[cols[i]].add(ExactLpEntry(rowIdx, ExactLpNumber.of(coeffs[i])))
                rhsList.add(ExactLpNumber.of(rhs))
                rowMeta.add(ExactLpRow(global = true, strict = strict))
                val slack = when {
                    freeSlack -> ExactLpBounds(null, null)
                    rangeUpper != null -> ExactLpBounds(zeroSide, ExactLpSide(ExactLpNumber.of(rangeUpper)))
                    else -> ExactLpBounds(ExactLpSide(zero, strict), null)
                }
                slackCols.add(ExactLpColumn(slack, integral = false))
            }
            if (!ok) return null
            val allColumns = List(n + slackCols.size) { idx ->
                if (idx < n) {
                    val s = graph.columns[idx]
                    ExactLpColumn(
                        ExactLpBounds(
                            s.exactLower?.let { ExactLpSide(ExactLpNumber.of(it), s.strictLower) },
                            s.exactUpper?.let { ExactLpSide(ExactLpNumber.of(it), s.strictUpper) },
                        ),
                        integral = s.kind != BnbColumnKind.REAL,
                    )
                } else slackCols[idx - n]
            }
            val costs = List(allColumns.size) { j ->
                val c = if (j <
                    n) graph.objective?.let {
                    if (j <
                        it.coefficients.size) it.exactCoeff(j) else BigFraction.ZERO
                } else null
                if (c == null || c.isZero) zero else ExactLpNumber.of(c)
            }
            val exactObj = ExactLpObjective(
                costs, ExactLpNumber.of(graph.objective?.exactConstant ?: BigFraction.ZERO), sense = Sense.MINIMIZE,
            )
            return ExactLpModel(colBuilders.toList(), rhsList, allColumns, rowMeta, exactObj)
        }
    }
}
