package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.lp.bounding.LpAutoConfig
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpPlan
import com.eignex.klause.lp.bounding.LpTechnique
import com.eignex.klause.lp.cut.AggregationMirSeparator
import com.eignex.klause.lp.cut.AllDifferentSeparator
import com.eignex.klause.lp.cut.CliqueCutSeparator
import com.eignex.klause.lp.cut.CutContext
import com.eignex.klause.lp.cut.CutPool
import com.eignex.klause.lp.cut.CutSeparator
import com.eignex.klause.lp.cut.FlowCoverSeparator
import com.eignex.klause.lp.cut.GccSeparator
import com.eignex.klause.lp.cut.ImpliedBoundSeparator
import com.eignex.klause.lp.cut.KnapsackCoverSeparator
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.SchedulingCompletionSeparator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.Cut
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpRow
import com.eignex.klause.lp.engine.ExactLpRowTerms
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpClaim
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpPricingOptions
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.engine.LpVerdict
import com.eignex.klause.lp.engine.Relation
import com.eignex.klause.lp.engine.authoritativeModel
import com.eignex.klause.lp.engine.ceilLong
import com.eignex.klause.lp.engine.certifiedTightObjectiveLowerBound
import com.eignex.klause.lp.engine.certifyLpBoundOnly
import com.eignex.klause.lp.engine.hasIntegralObjective
import com.eignex.klause.lp.engine.lowerBoundDouble
import com.eignex.klause.lp.relaxation.CpToLpRelaxation
import com.eignex.klause.lp.relaxation.LeafRealSolver
import com.eignex.klause.lp.relaxation.LpRelaxation
import com.eignex.klause.lp.relaxation.withModel
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationResult
import com.eignex.klause.propagation.PropagationSession
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs
import kotlin.math.ceil
import kotlin.math.floor
import kotlin.math.round

/**
 * Pluggable finite-domain propagation and LP adapter for [BnbEngine].
 *
 * Bridges [PropagationSession], [CpToLpRelaxation], [BnbNodeLpDriver], unified `lp/cut` separators,
 * reduced-cost fixing, LP-guided rounding heuristics, and [LeafRealSolver] onto the modular B&B engine.
 * In numerical mode (`solveContext.numericalDeductions == true`), performs zero exact certification.
 */
internal class FiniteBnbAdapter(
    val problem: BakedProblem,
    val objective: LinearObjective,
    val params: BacktrackParams,
    val plan: LpPlan,
    val lpConfig: LpConfig,
    val solveContext: LpSolveContext,
    val sink: SolveStatsSink,
    val session: PropagationSession,
    private val rootCpLevel: Int,
    private var relaxation: LpRelaxation,
    val driver: BnbNodeLpDriver,
    private val leafRealSolver: LeafRealSolver?,
    private val boundSupplier: () -> Double,
    private val onLocalIncumbent: (Sample, Double) -> Unit,
    private val onDualBound: (Double) -> Unit,
) : BnbNodeAdapter, AutoCloseable {

    private val cpSyncedPath = ArrayList<BnbNode>()
    private val cpNodeLevels = ArrayList<Int>()
    private val cutPool = CutPool(maxCuts = MAX_ROOT_CUTS)
    private val structuralSeparators: List<CutSeparator> = buildSeparators()
    private var nextCutRowId: Long = driver.solver.state.rows.lastId + 1L
    private var roundingAttempts = 0L
    private var rootCutsApplied = false
    private var leftRoot = false

    val hasReals: Boolean = problem.numRealVars > 0
    val objectiveConstant: Double = relaxation.objectiveConstant.toDouble()

    override val numColumns: Int get() = relaxation.model.n
    override val integralObjective: Boolean =
        !hasReals && (objective.realCoefficientValues.isEmpty() || objective.realCoefficientValues.all { it == 0.0 })
    override val numericalMode: Boolean get() = solveContext.numericalDeductions

    var rootCutRoundsRun: Int = 0
        private set
    var rootCutsAddedCount: Int = 0
        private set

    override fun columnKind(column: Int): BnbColumnKind {
        if (column !in 0 until relaxation.colVarId.size) return BnbColumnKind.REAL
        if (relaxation.colRealId[column] >= 0) return BnbColumnKind.REAL
        if (relaxation.colVarId[column] < 0) return BnbColumnKind.REAL
        return if (relaxation.colIsBool[column]) BnbColumnKind.BOOLEAN else BnbColumnKind.INTEGER
    }

    override fun columnLower(column: Int): Double {
        if (column in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[column]
            if (v >= 0 && relaxation.colRealId[column] < 0) {
                return if (relaxation.colIsBool[column]) {
                    when (session.boolValue(v)) {
                        true -> 1.0
                        false, null -> 0.0
                    }
                } else {
                    session.intDomain(v).min.toDouble()
                }
            }
        }
        return driver.solver.state.model.column(column).bounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
    }

    override fun columnUpper(column: Int): Double {
        if (column in relaxation.colVarId.indices) {
            val v = relaxation.colVarId[column]
            if (v >= 0 && relaxation.colRealId[column] < 0) {
                return if (relaxation.colIsBool[column]) {
                    when (session.boolValue(v)) {
                        false -> 0.0
                        true, null -> 1.0
                    }
                } else {
                    session.intDomain(v).max.toDouble()
                }
            }
        }
        return driver.solver.state.model.column(column).bounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
    }

    override fun syncToNode(node: BnbNode, stop: ExecutionControl): BnbPropagationOutcome {
        if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        if (node.depth > 0) leftRoot = true

        // 1. Sync finite-domain PropagationSession via LCA.
        val targetPath = node.pathFromRoot()
        var lcaIdx = 0
        val maxCommon = minOf(cpSyncedPath.size, targetPath.size)
        while (lcaIdx < maxCommon && cpSyncedPath[lcaIdx] === targetPath[lcaIdx]) {
            lcaIdx++
        }
        val targetCpLevel = if (lcaIdx == 0) rootCpLevel else cpNodeLevels[lcaIdx - 1]
        session.popToLevel(targetCpLevel)
        while (cpSyncedPath.size > lcaIdx) {
            cpSyncedPath.removeAt(cpSyncedPath.lastIndex)
            cpNodeLevels.removeAt(cpNodeLevels.lastIndex)
        }

        for (i in lcaIdx until targetPath.size) {
            if (stop()) return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
            val step = targetPath[i]
            val propOk = applyCpStep(step)
            if (!propOk) {
                // Undo failed step so cpSyncedPath stays consistent with session.
                val revertLevel = if (cpNodeLevels.isEmpty()) rootCpLevel else cpNodeLevels[cpNodeLevels.size - 1]
                session.popToLevel(revertLevel)
                return BnbPropagationOutcome.Infeasible()
            }
            cpSyncedPath.add(step)
            cpNodeLevels.add(session.decisionLevel)
        }

        // 2. Collect tightened finite-domain bounds from PropagationSession to mirror into LP.
        val extraBounds = collectTightenedCpBounds()

        // 3. Sync LP solver via LCA (also applies any real [l, u] box updates and local linear rows).
        return when (driver.syncTo(node, extraBounds = extraBounds, stop = stop)) {
            true -> BnbPropagationOutcome.Consistent(extraBounds)
            false -> BnbPropagationOutcome.Infeasible()
            null -> BnbPropagationOutcome.Indeterminate(
                if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
            )
        }
    }

    private fun applyCpStep(step: BnbNode): Boolean {
        for (change in step.boundChanges) {
            val col = change.column
            if (col !in relaxation.colVarId.indices) continue
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val res = if (relaxation.colIsBool[col]) {
                val desired = if (change.upper) {
                    if (change.bound.approximation < 0.5) false else continue
                } else {
                    if (change.bound.approximation > 0.5) true else continue
                }
                val cur = session.boolValue(v)
                if (cur != null) {
                    if (cur == desired) PropagationResult.Implied.EMPTY else PropagationResult.Unsat()
                } else {
                    session.pinBool(v, desired)
                }
            } else {
                val dom = session.intDomain(v)
                if (change.upper) {
                    val hi = floor(change.bound.approximation).toLong()
                    when {
                        hi < dom.min -> PropagationResult.Unsat()
                        hi >= dom.max -> PropagationResult.Implied.EMPTY
                        else -> session.pinIntAtMost(v, hi)
                    }
                } else {
                    val lo = ceil(change.bound.approximation).toLong()
                    when {
                        lo > dom.max -> PropagationResult.Unsat()
                        lo <= dom.min -> PropagationResult.Implied.EMPTY
                        else -> session.pinIntAtLeast(v, lo)
                    }
                }
            }
            if (res is PropagationResult.Unsat) return false
        }
        // Also handle adapter-specific CP decisions for variables outside the LP (e.g., domain holes).
        val extra = step.adapterState as? CpBranchAction ?: return true
        val res = when (extra) {
            is CpBranchAction.BoolPin -> {
                val cur = session.boolValue(extra.varId)
                if (cur != null) {
                    if (cur == extra.value) PropagationResult.Implied.EMPTY else PropagationResult.Unsat()
                } else session.pinBool(extra.varId, extra.value)
            }
            is CpBranchAction.IntAtMost -> session.pinIntAtMost(extra.varId, extra.bound)
            is CpBranchAction.IntAtLeast -> session.pinIntAtLeast(extra.varId, extra.bound)
            is CpBranchAction.IntEqual -> session.pinInt(extra.varId, extra.value)
        }
        return res !is PropagationResult.Unsat
    }

    private fun collectTightenedCpBounds(): List<BnbBoundChange> {
        val stateModel = driver.solver.state.model
        val changes = ArrayList<BnbBoundChange>()
        val n = minOf(stateModel.n, relaxation.colVarId.size)
        for (col in 0 until n) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val lpBounds = stateModel.column(col).bounds
            val curLo = lpBounds.lower?.number?.approximation ?: Double.NEGATIVE_INFINITY
            val curHi = lpBounds.upper?.number?.approximation ?: Double.POSITIVE_INFINITY
            if (relaxation.colIsBool[col]) {
                when (session.boolValue(v)) {
                    true -> if (curLo < 1.0) changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L)))
                    false -> if (curHi > 0.0) changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)))
                    null -> Unit
                }
            } else {
                val dom = session.intDomain(v)
                if (dom.min.toDouble() > curLo) {
                    changes.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(dom.min)))
                }
                if (dom.max.toDouble() < curHi) {
                    changes.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(dom.max)))
                }
            }
        }
        return changes
    }

    override fun solveNodeLp(node: BnbNode, warm: Basis?, stop: ExecutionControl): BnbNodeLpResult {
        sink.lp.observeNodePass()
        sink.lp.observeSolve()
        var (term, floatRes) = driver.solveCurrentFloat(node, warm, stop)
        var metrics = driver.solver.lastMetrics
        sink.lp.observeEngineCost(LpRoute.NODE, metrics)
        var totalIters = metrics.pivots
        // Retry cold-started once if a warm-started node solve hits non-optimal/numerical trouble.
        if (!stop() && warm != null &&
            term != LpFloatTermination.OPTIMAL_CANDIDATE &&
            term != LpFloatTermination.INFEASIBLE_CANDIDATE &&
            term != LpFloatTermination.UNBOUNDED_CANDIDATE &&
            term != LpFloatTermination.CANCELLED
        ) {
            sink.lp.observeSolve()
            val retry = driver.solveCurrentFloat(node, null, stop)
            term = retry.first
            floatRes = retry.second
            metrics = driver.solver.lastMetrics
            sink.lp.observeEngineCost(LpRoute.NODE, metrics)
            totalIters += metrics.pivots
        }
        return interpretLpResult(node, term, floatRes, totalIters, stop)
    }

    private fun interpretLpResult(
        node: BnbNode,
        term: LpFloatTermination?,
        floatRes: FloatLpResult?,
        iters: Int,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        val workingModel = driver.solver.state.ownerWorkingModel()
        return when (term) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> {
                if (numericalMode) {
                    sink.lp.observeInfeasiblePrune()
                    BnbNodeLpResult.Infeasible(exactCertified = false, iterations = iters)
                } else {
                    val certified = certifyInfeasibleExact(workingModel, stop)
                    if (certified) {
                        sink.lp.observeInfeasiblePrune()
                        BnbNodeLpResult.Infeasible(exactCertified = true, iterations = iters)
                    } else if (stop()) {
                        BnbNodeLpResult.Indeterminate(reason = TerminationReason.Cancelled, iterations = iters)
                    } else {
                        // Exact infeasibility declined on float candidate: retain sound inherited dual bound.
                        fallbackNodeResult(node, floatRes, iters)
                    }
                }
            }

            LpFloatTermination.OPTIMAL_CANDIDATE -> {
                val res = floatRes ?: return fallbackNodeResult(node, null, iters)
                val (certBound, exactBound) = computeDualBound(workingModel, res, stop)
                val fullObj = res.objective + objectiveConstant
                BnbNodeLpResult.Optimal(
                    objective = fullObj,
                    certifiedBound = certBound,
                    exactBound = exactBound,
                    primal = res.primal,
                    duals = res.duals,
                    basis = res.basis,
                    iterations = iters,
                )
            }

            LpFloatTermination.UNBOUNDED_CANDIDATE -> {
                val primal = floatRes?.primal ?: DoubleArray(numColumns)
                val ray = (driver.solver.let { null as DoubleArray? }) ?: DoubleArray(numColumns)
                BnbNodeLpResult.Unbounded(primal, ray, iters)
            }

            LpFloatTermination.CANCELLED -> BnbNodeLpResult.Indeterminate(
                reason = TerminationReason.Cancelled,
                iterations = iters,
            )

            else -> if (stop()) {
                BnbNodeLpResult.Indeterminate(reason = TerminationReason.Cancelled, iterations = iters)
            } else {
                // Non-fatal LP stop (work/iteration/numerical): preserve parent bound and keep branching.
                fallbackNodeResult(node, floatRes, iters)
            }
        }
    }

    private fun fallbackNodeResult(
        node: BnbNode,
        floatRes: FloatLpResult?,
        iters: Int,
    ): BnbNodeLpResult.Optimal = BnbNodeLpResult.Optimal(
        objective = node.dualBound,
        certifiedBound = node.dualBound,
        exactBound = node.exactDualBound,
        primal = floatRes?.primal ?: DoubleArray(numColumns),
        duals = DoubleArray(0),
        basis = null,
        iterations = iters,
    )

    private fun certifyInfeasibleExact(workingModel: LpModel?, stop: ExecutionControl): Boolean {
        if (workingModel == null || stop()) return false
        val certified = driver.solver.solve(
            warm = null,
            token = stop,
            claim = LpClaim.CONTRADICTION,
        )
        return certified?.farkasRay != null || certified?.rationalConflict != null
    }

    private fun computeDualBound(
        workingModel: LpModel?,
        res: FloatLpResult,
        stop: ExecutionControl,
    ): Pair<Double, BigFraction?> {
        if (workingModel == null || stop()) return Double.NEGATIVE_INFINITY to null
        val observer = sink.lp.certificationObserver(LpRoute.NODE)
        if (numericalMode) {
            val cert = FloatDeductionCertificate.of(workingModel, res.duals, observer)
            if (cert != null) {
                val full = cert.roundedLowerBound + objectiveConstant
                if (full.isFinite()) return full to null
            }
            // Fallback only if duals could not form a FloatDeductionCertificate (e.g. open side):
            // never over-prune, return -Infinity so search continues safely.
            return Double.NEGATIVE_INFINITY to null
        }
        // Exact mode: Neumaier-Shcherbina / Int128 safe bound, escalating to certifyLpBoundOnly if needed.
        val tight =
            certifiedTightObjectiveLowerBound(workingModel, res.duals, observer, solveContext.certificationPolicy)
        if (tight != null && tight.isFinite()) {
            val full = tight + objectiveConstant
            val exact = BigFraction.ofDouble(tight)?.plus(BigFraction.ofLong(relaxation.objectiveConstant))
            return full to exact
        }
        val boundOnly = certifyLpBoundOnly(
            workingModel,
            res.duals,
            solveContext.reconstructionLimits,
            stop,
            observer,
            solveContext.certificationPolicy,
        ).bound?.value
        if (boundOnly != null) {
            val fullExact = boundOnly + BigFraction.ofLong(relaxation.objectiveConstant)
            val rounded = if (workingModel.hasIntegralObjective()) {
                fullExact.ceilLong()?.let(BigFraction::ofLong) ?: fullExact
            } else fullExact
            return (rounded.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY) to rounded
        }
        return Double.NEGATIVE_INFINITY to null
    }

    /**
     * Bounded root cut rounds through unified `lp/cut` (structural separators + [ModelCutSeparator]
     * Gomory/MIR/c-MIR/`{0, 1/2}`), appending global cuts permanently to `driver.solver` and
     * re-solving warm-started.
     */
    @Suppress("CyclomaticComplexMethod", "LongMethod")
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS) || stop()) return initial
        rootCutsApplied = true
        val maxRounds = if (lpConfig.emphasis.ordinal >= com.eignex.klause.lp.bounding.LpEmphasis.AGGRESSIVE.ordinal) {
            AGGRESSIVE_ROOT_CUT_ROUNDS
        } else {
            DEFAULT_ROOT_CUT_ROUNDS
        }
        var current: BnbNodeLpResult.Optimal = initial
        var totalCutWork = 0L
        var totalCutsAdded = 0
        var stalledRounds = 0

        for (round in 0 until maxRounds) {
            if (stop() || totalCutWork >= ROOT_CUT_WORK_LIMIT || totalCutsAdded >= MAX_ROOT_CUTS) break
            val workingModel = driver.solver.state.ownerWorkingModel() ?: break
            val exactModel = driver.solver.state.model
            val curRel = relaxation.withModel(workingModel)
            relaxation = curRel

            val scopedRows = ArrayList<LpScopedRow>()
            var candidatesSeen = 0

            // 1. Structural separators from lp/cut (KnapsackCover, Clique, AggregationMir, FlowCover, etc.)
            if (structuralSeparators.isNotEmpty() && !stop()) {
                val ctx = CutContext(problem, curRel, current.primal, session, stop) { w -> totalCutWork += w }
                val structural = ArrayList<Cut>()
                for (sep in structuralSeparators) {
                    if (stop() || totalCutWork >= ROOT_CUT_WORK_LIMIT) break
                    val produced = sep.separate(ctx)
                    candidatesSeen += produced.size
                    for (cut in produced) {
                        if (cut.global && cutPool.add(cut)) {
                            structural.add(cut)
                        }
                    }
                }
                for (cut in structural.take(MAX_CUTS_PER_ROUND / 2)) {
                    cutToScopedRow(cut, nextCutRowId++)?.let(scopedRows::add)
                }
            }

            // 2. Unified ModelCutSeparator (integer tableau Gomory + MIR, row c-MIR, {0, 1/2} pairs).
            if (!stop() && totalCutWork < ROOT_CUT_WORK_LIMIT) {
                val remainingSlots = (MAX_CUTS_PER_ROUND - scopedRows.size).coerceAtLeast(4)
                val modelCuts = ModelCutSeparator.separate(
                    exactModel = exactModel,
                    lpModel = workingModel,
                    basis = current.basis,
                    primal = current.primal,
                    numericalMode = numericalMode,
                    globalBoundsOnly = true,
                    maxCuts = remainingSlots,
                    workLimit = (ROOT_CUT_WORK_LIMIT - totalCutWork).coerceAtMost(ROOT_ROUND_WORK_LIMIT),
                    stop = stop,
                    onWork = { w -> totalCutWork += w },
                )
                candidatesSeen += modelCuts.size
                for (mc in modelCuts) {
                    if (mc.integerCut != null && !cutPool.add(mc.integerCut)) continue
                    scopedRows.add(mc.toScopedRow(nextCutRowId++))
                    if (scopedRows.size >= MAX_CUTS_PER_ROUND) break
                }
            }

            if (scopedRows.isEmpty()) break

            val appended = driver.solver.append(emptyList(), scopedRows, scoped = false, token = stop)
            if (!appended || stop()) break
            totalCutsAdded += scopedRows.size
            rootCutsAddedCount += scopedRows.size
            rootCutRoundsRun++
            sink.lp.observeCuts(scopedRows.size)
            sink.lp.observeCutAccounting(candidatesSeen, scopedRows.size, totalCutsAdded)

            // Re-solve warm-started from the previous optimal basis (extended with new cut slacks).
            sink.lp.observeSolve()
            val (term, floatRes) = driver.solveCurrentFloat(node, current.basis, stop)
            val metrics = driver.solver.lastMetrics
            sink.lp.observeEngineCost(LpRoute.ROOT, metrics)
            val nextRes = interpretLpResult(node, term, floatRes, metrics.pivots, stop)
            when (nextRes) {
                is BnbNodeLpResult.Infeasible -> return nextRes
                is BnbNodeLpResult.Optimal -> {
                    val prevObj = current.objective
                    val gain = nextRes.objective - prevObj
                    current = nextRes
                    val scale = maxOf(1.0, abs(prevObj))
                    if (gain <= TAILING_OFF_REL * scale) {
                        stalledRounds++
                        if (stalledRounds >= 2) break
                    } else {
                        stalledRounds = 0
                    }
                }
                else -> break
            }
        }
        return current
    }

    private fun cutToScopedRow(cut: Cut, id: Long): LpScopedRow? {
        val terms = cut.terms
        val size = terms.size
        if (size == 0) return null
        val flip = cut.rel == Relation.GE
        val cols = IntArray(size) { terms.columnAt(it) }
        val rowTerms = ExactLpRowTerms.fromColumns(cols) { idx ->
            val c = terms.coefficientAt(idx)
            ExactLpNumber.of(if (flip) -c else c)
        }
        val rhs = ExactLpNumber.of(if (flip) -cut.rhs else cut.rhs)
        val slack = ExactLpColumn(ExactLpBounds(lower = ExactLpSide(ExactLpNumber.of(0L))), integral = false)
        return LpScopedRow(id, rowTerms, rhs, slack, ExactLpRow(global = cut.global))
    }

    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        if (!cutoff.isFinite() || !result.certifiedBound.isFinite() || stop()) {
            return BnbPropagationOutcome.Consistent()
        }
        val gap = cutoff - result.certifiedBound
        if (gap < 0.0) return BnbPropagationOutcome.Infeasible()
        val workingModel = driver.solver.state.ownerWorkingModel() ?: return BnbPropagationOutcome.Consistent()
        val cert = if (numericalMode) {
            FloatDeductionCertificate.of(workingModel, result.duals)
        } else null
        val n = minOf(workingModel.n, relaxation.colVarId.size)
        val tightened = ArrayList<BnbBoundChange>()

        for (col in 0 until n) {
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val rc = if (cert != null) {
                cert.reducedCost(col)
            } else {
                // Only fix in exact mode when we have a certified float slack margin well above rounding.
                continue
            }
            if (!rc.isFinite() || abs(rc) <= RC_FIX_TOL) continue
            val moveLimit = gap / abs(rc)
            if (!moveLimit.isFinite()) continue
            val intMove = floor(moveLimit - RC_FIX_SAFETY).toLong()
            if (intMove < 0L) continue
            if (relaxation.colIsBool[col]) {
                if (session.boolValue(v) != null) continue
                if (rc > 0.0 && intMove == 0L) {
                    if (session.pinBool(v, false) is PropagationResult.Unsat) return BnbPropagationOutcome.Infeasible()
                    tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)))
                    sink.lp.observeFix()
                } else if (rc < 0.0 && intMove == 0L) {
                    if (session.pinBool(v, true) is PropagationResult.Unsat) return BnbPropagationOutcome.Infeasible()
                    tightened.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L)))
                    sink.lp.observeFix()
                }
            } else {
                val dom = session.intDomain(v)
                if (dom.isFixed) continue
                if (rc > 0.0) {
                    val newMax = if (dom.min > Long.MAX_VALUE - intMove) Long.MAX_VALUE else dom.min + intMove
                    if (newMax < dom.max) {
                        if (session.pinIntAtMost(v, newMax) is PropagationResult.Unsat) {
                            return BnbPropagationOutcome.Infeasible()
                        }
                        tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(newMax)))
                        sink.lp.observeFix()
                    }
                } else if (rc < 0.0) {
                    val newMin = if (dom.max < Long.MIN_VALUE + intMove) Long.MIN_VALUE else dom.max - intMove
                    if (newMin > dom.min) {
                        if (session.pinIntAtLeast(v, newMin) is PropagationResult.Unsat) {
                            return BnbPropagationOutcome.Infeasible()
                        }
                        tightened.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(newMin)))
                        sink.lp.observeFix()
                    }
                }
            }
        }
        if (tightened.isNotEmpty()) {
            // Update recorded CP level for the current node so backtracking restores reduced-cost fixes too.
            if (!cpNodeLevels.isEmpty()) {
                cpNodeLevels[cpNodeLevels.size - 1] = session.decisionLevel
            }
            if (driver.applyNodeEdits(tightened, emptyList(), stop) == false) {
                return BnbPropagationOutcome.Infeasible()
            }
        }
        return BnbPropagationOutcome.Consistent(tightened)
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? = driver.probeColumnFloat(column, floorValue, result.basis, iterationLimit, stop)

    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (stop()) return BnbIncumbentCheck.Indeterminate(TerminationReason.Cancelled)

        val allLpDiscreteIntegral = isLpDiscreteIntegral(result.primal)
        if (allLpDiscreteIntegral) {
            val verified = tryVerifyRoundedPoint(result.primal, stop)
            if (verified != null) {
                return verified
            }
            // LP discrete columns are integral, but either a CP variable outside LP is unfixed or a hole/factor
            // rejected the rounded point -> branch on an unfixed CP variable if any exists.
            findUnfixedCpBranch()?.let { return BnbIncumbentCheck.NeedsBranching(it) }
            // Every CP variable is fixed, yet the point failed verification -> node is infeasible.
            return BnbIncumbentCheck.Infeasible
        }

        // Fractional LP point: periodically run a fast LP-guided rounding dive to find strong incumbents early.
        if (node.depth <= 4 || (roundingAttempts++ % ROUNDING_CADENCE == 0L)) {
            val rounded = tryRoundingHeuristic(result.primal, stop)
            if (rounded != null) {
                return rounded
            }
        }
        return BnbIncumbentCheck.NeedsBranching(null)
    }

    private fun isLpDiscreteIntegral(primal: DoubleArray): Boolean {
        val limit = minOf(primal.size, relaxation.colVarId.size)
        for (col in 0 until limit) {
            if (columnKind(col) == BnbColumnKind.REAL) continue
            val v = primal[col]
            if (!v.isFinite()) return false
            if (abs(v - round(v)) > INTEGRALITY_TOL) return false
        }
        return true
    }

    private fun tryVerifyRoundedPoint(primal: DoubleArray, stop: ExecutionControl): BnbIncumbentCheck.Feasible? {
        val savedLevel = session.decisionLevel
        try {
            val limit = minOf(primal.size, relaxation.colVarId.size)
            for (col in 0 until limit) {
                if (stop()) return null
                val v = relaxation.colVarId[col]
                if (v < 0 || relaxation.colRealId[col] >= 0) continue
                val rounded = round(primal[col]).toLong()
                val res = if (relaxation.colIsBool[col]) {
                    val b = rounded != 0L
                    val cur = session.boolValue(v)
                    if (cur != null) {
                        if (cur == b) PropagationResult.Implied.EMPTY else PropagationResult.Unsat()
                    } else session.pinBool(v, b)
                } else {
                    val dom = session.intDomain(v)
                    if (!dom.contains(rounded)) PropagationResult.Unsat()
                    else if (dom.isFixed) PropagationResult.Implied.EMPTY
                    else session.pinInt(v, rounded)
                }
                if (res is PropagationResult.Unsat) return null
            }
            // Pin any remaining unfixed discrete CP variables (e.g. auxiliary/objective vars outside LP) if trivial.
            for (b in 0 until problem.numBoolVars) {
                if (session.boolValue(b) == null) {
                    if (session.pinBool(b, false) is PropagationResult.Unsat) return null
                }
            }
            for (i in 0 until problem.numIntVars) {
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return null
                }
            }
            return completeAndScoreSample(stop)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun tryRoundingHeuristic(primal: DoubleArray, stop: ExecutionControl): BnbIncumbentCheck.Feasible? {
        val savedLevel = session.decisionLevel
        try {
            // Fix fractional LP discrete columns in order of closest-to-integer first, propagating after each pin.
            val cols = IntArrayList()
            val limit = minOf(primal.size, relaxation.colVarId.size)
            for (col in 0 until limit) {
                if (columnKind(col) == BnbColumnKind.REAL) continue
                val v = relaxation.colVarId[col]
                if (v < 0) continue
                val fixed = if (relaxation.colIsBool[col]) {
                    session.boolValue(v) != null
                } else {
                    session.intDomain(v).isFixed
                }
                if (!fixed) cols.add(col)
            }
            val arr = cols.toIntArray()
            val dist = DoubleArray(arr.size) { i ->
                val x = primal[arr[i]]
                abs(x - round(x))
            }
            val order = com.eignex.util.arrays.argsortBy(arr.size) { a, b -> dist[a].compareTo(dist[b]) }
            for (pos in order) {
                if (stop()) return null
                val col = arr[pos]
                val v = relaxation.colVarId[col]
                val x = primal[col]
                if (relaxation.colIsBool[col]) {
                    if (session.boolValue(v) != null) continue
                    val pref = x >= 0.5
                    var r = session.pinBool(v, pref)
                    if (r is PropagationResult.Unsat) {
                        r = session.pinBool(v, !pref)
                        if (r is PropagationResult.Unsat) return null
                    }
                } else {
                    val dom = session.intDomain(v)
                    if (dom.isFixed) continue
                    val target = round(x).toLong().coerceIn(dom.min, dom.max)
                    val candidate = if (dom.contains(target)) target else dom.min
                    var r = session.pinInt(v, candidate)
                    if (r is PropagationResult.Unsat) {
                        val alt = if (x >= candidate) (candidate + 1L) else (candidate - 1L)
                        if (alt in dom.min..dom.max && dom.contains(alt)) {
                            r = session.pinInt(v, alt)
                        }
                        if (r is PropagationResult.Unsat) return null
                    }
                }
            }
            // Fix any remaining CP vars outside LP.
            for (b in 0 until problem.numBoolVars) {
                if (session.boolValue(b) == null) {
                    var r = session.pinBool(b, false)
                    if (r is PropagationResult.Unsat) {
                        r = session.pinBool(b, true)
                        if (r is PropagationResult.Unsat) return null
                    }
                }
            }
            for (i in 0 until problem.numIntVars) {
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return null
                }
            }
            return completeAndScoreSample(stop)
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun completeAndScoreSample(stop: ExecutionControl): BnbIncumbentCheck.Feasible? {
        if (stop()) return null
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return null }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return null
            d.min
        }
        var sample = Sample(bools, ints)
        if (hasReals) {
            val leaf = leafRealSolver?.solve(sample, stop, params.toleranceCheck) ?: return null
            when (leaf.verdict) {
                LpVerdict.FEASIBLE, LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM, LpVerdict.UNBOUNDED -> Unit
                else -> return null
            }
            if (leaf.toleranceCompletion && params.toleranceCheck == null) return null
            sample = sample.copy(reals = leaf.reals, exactReals = leaf.exactReals)
        }
        if (params.toleranceCheck?.invoke(sample) == false) return null
        val exactObj = (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
        val objDouble = exactObj?.toDouble() ?: objective.evaluate(sample)
        if (!objDouble.isFinite()) return null
        return BnbIncumbentCheck.Feasible(objDouble, exactObj, sample)
    }

    private fun findUnfixedCpBranch(): BnbBranch? {
        for (b in 0 until problem.numBoolVars) {
            if (session.boolValue(b) == null) {
                val col = relaxation.boolColOf[b]
                val c0 = BnbBranchChild(
                    boundChanges = if (col >=
                        0) listOf(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L))) else emptyList(),
                    adapterState = CpBranchAction.BoolPin(b, false),
                    preferred = true,
                )
                val c1 = BnbBranchChild(
                    boundChanges = if (col >=
                        0) listOf(BnbBoundChange(col, upper = false, ExactLpNumber.of(1L))) else emptyList(),
                    adapterState = CpBranchAction.BoolPin(b, true),
                    preferred = false,
                )
                return BnbBranch(listOf(c0, c1), BnbBranchSource.ADAPTER, col)
            }
        }
        for (i in 0 until problem.numIntVars) {
            val dom = session.intDomain(i)
            if (!dom.isFixed) {
                val mid = dom.min + (dom.max - dom.min) / 2L
                val col = relaxation.intColOf[i]
                val cDown = BnbBranchChild(
                    boundChanges = if (col >=
                        0) listOf(BnbBoundChange(col, upper = true, ExactLpNumber.of(mid))) else emptyList(),
                    adapterState = CpBranchAction.IntAtMost(i, mid),
                    preferred = true,
                )
                val cUp = BnbBranchChild(
                    boundChanges = if (col >=
                        0) listOf(BnbBoundChange(col, upper = false, ExactLpNumber.of(mid + 1L))) else emptyList(),
                    adapterState = CpBranchAction.IntAtLeast(i, mid + 1L),
                    preferred = false,
                )
                return BnbBranch(listOf(cDown, cUp), BnbBranchSource.ADAPTER, col)
            }
        }
        return null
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
    ): List<BnbBranchChild> {
        val frac = value - floor(value)
        val down = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = true, ExactLpNumber.of(floorValue))),
            preferred = !preferUpper,
            branchColumn = column,
            branchUpper = true,
            branchFraction = frac,
            estimatedBound = downEstimate,
        )
        val up = BnbBranchChild(
            boundChanges = listOf(BnbBoundChange(column, upper = false, ExactLpNumber.of(floorValue + 1L))),
            preferred = preferUpper,
            branchColumn = column,
            branchUpper = false,
            branchFraction = frac,
            estimatedBound = upEstimate,
        )
        return listOf(down, up)
    }

    override fun externalIncumbentCutoff(): Double {
        val ext = boundSupplier()
        if (!ext.isFinite()) return Double.POSITIVE_INFINITY
        return if (integralObjective) ext else ext
    }

    override fun onDualBoundImproved(bound: Double, exactBound: BigFraction?) {
        if (bound.isFinite()) {
            if (!leftRoot) {
                sink.lp.observeRootBound(0, bound)
            }
            onDualBound(bound)
        }
    }

    override fun onIncumbentFound(objective: Double, exactObjective: BigFraction?, witness: Any) {
        val sample = witness as? Sample ?: return
        onLocalIncumbent(sample, objective)
    }

    override fun onNodeClosed(node: BnbNode, prunedByBound: Boolean, exactEvidence: Any?) {
        if (prunedByBound) {
            sink.lp.observePrune()
        }
    }

    override fun closesGap(
        incumbent: Double,
        exactIncumbent: BigFraction?,
        bound: Double,
        exactBound: BigFraction?,
    ): Boolean {
        val gap = params.optimalityGap ?: return false
        val inc = exactIncumbent ?: BigFraction.ofDouble(incumbent) ?: return false
        val bnd = exactBound ?: BigFraction.ofDouble(bound) ?: return false
        return gap.closes(inc, bnd)
    }

    private fun buildSeparators(): List<CutSeparator> = buildList {
        add(KnapsackCoverSeparator())
        add(AggregationMirSeparator())
        add(CliqueCutSeparator())
        if (plan.flowCoverCuts || lpConfig.resolved(LpTechnique.CUTS)) add(FlowCoverSeparator())
        if (plan.impliedBoundCuts) add(ImpliedBoundSeparator())
        if (plan.cuts) {
            add(AllDifferentSeparator())
            add(GccSeparator())
        }
        if (plan.schedulingCompletionCuts) {
            val resourceIds = (0 until problem.numFactors)
                .filter {
                    val f = problem.factors[it]
                    f is com.eignex.klause.factor.scheduling.Cumulative && f.starts.size >= 2
                }
                .toIntArray()
            if (resourceIds.isNotEmpty()) add(SchedulingCompletionSeparator(resourceIds))
        }
    }

    override fun close() {
        leafRealSolver?.close()
        driver.close()
        session.releaseRetainedState()
    }

    private sealed interface CpBranchAction {
        data class BoolPin(val varId: Int, val value: Boolean) : CpBranchAction
        data class IntAtMost(val varId: Int, val bound: Long) : CpBranchAction
        data class IntAtLeast(val varId: Int, val bound: Long) : CpBranchAction
        data class IntEqual(val varId: Int, val value: Long) : CpBranchAction
    }

    internal sealed interface OpenOutcome {
        data class Ready(val adapter: FiniteBnbAdapter) : OpenOutcome
        data object Infeasible : OpenOutcome
        data object Unsupported : OpenOutcome
    }

    companion object {
        private const val INTEGRALITY_TOL = 1e-6
        private const val RC_FIX_TOL = 1e-7
        private const val RC_FIX_SAFETY = 1e-6
        private const val ROUNDING_CADENCE = 8L
        private const val DEFAULT_ROOT_CUT_ROUNDS = 6
        private const val AGGRESSIVE_ROOT_CUT_ROUNDS = 10
        private const val MAX_CUTS_PER_ROUND = 24
        private const val MAX_ROOT_CUTS = 128
        private const val ROOT_CUT_WORK_LIMIT = 2_000_000L
        private const val ROOT_ROUND_WORK_LIMIT = 400_000L
        private const val TAILING_OFF_REL = 1e-5

        /**
         * Attempt to open a [FiniteBnbAdapter] for [problem] + [objective]. Distinguishes proven root
         * infeasibility from models whose LP relaxation cannot be emitted.
         */
        @Suppress("LongParameterList")
        fun open(
            problem: BakedProblem,
            objective: LinearObjective,
            params: BacktrackParams,
            lpConfig: LpConfig,
            solveContext: LpSolveContext,
            sink: SolveStatsSink,
            boundSupplier: () -> Double,
            onLocalIncumbent: (Sample, Double) -> Unit,
            onDualBound: (Double) -> Unit,
            stop: ExecutionControl,
        ): OpenOutcome {
            if (params.componentFactory != null ||
                problem.requiresRealCompletionSearch() ||
                problem.statesRealChoices()
            ) {
                return OpenOutcome.Unsupported
            }
            val plan = LpAutoConfig.resolve(problem, lpConfig, params.lpPlan, objective)
            if (!plan.bounding) return OpenOutcome.Unsupported
            val session = PropagationSession(problem, stop)
            if (session.isUnsatAtRoot) {
                session.releaseRetainedState()
                return OpenOutcome.Infeasible
            }
            val seedRes = session.seed(params.assumptions)
            if (seedRes is PropagationResult.Unsat) {
                session.releaseRetainedState()
                return OpenOutcome.Infeasible
            }
            val rootCpLevel = session.decisionLevel
            val relaxer = CpToLpRelaxation(
                problem = problem,
                objective = objective,
                elementHull = plan.element,
                tableHull = plan.table,
                cumulative = plan.cumulative,
                diffn = plan.diffn,
                cumulativeTimeIndexed = plan.cumulativeTimeIndexed,
                nValueHull = plan.nValue,
                regularHull = plan.regular,
                mddHull = plan.mdd,
                gccCountHull = plan.gccCount,
                circuitArcs = plan.circuit,
                realResidual = plan.realResidual,
                linMaxTightFace = plan.linMaxTightFace,
                productMcCormick = plan.productMcCormick,
                booleanRlt = plan.booleanRlt,
            )
            val relaxation = try {
                relaxer.build(session, cancellation = stop)
            } catch (_: Throwable) {
                session.releaseRetainedState()
                return OpenOutcome.Unsupported
            }
            if (relaxation.model.n == 0 || relaxation.model.m == 0) {
                session.releaseRetainedState()
                return OpenOutcome.Unsupported
            }
            val exactModel = relaxation.model.authoritativeModel() ?: run {
                session.releaseRetainedState()
                return OpenOutcome.Unsupported
            }
            val pricing = LpPricingOptions(zeroObjective = params.zeroObjectivePricing)
            val scopedSolver = LpScopedSolver(
                initial = LpExactState(exactModel),
                cancellation = stop,
                context = solveContext,
                pricing = pricing,
            )
            val driver = BnbNodeLpDriver(scopedSolver)
            val leafSolver = if (problem.numRealVars > 0) {
                LeafRealSolver(problem, objective, plan.componentSplit, sink.lp, solveContext, pricing)
            } else null
            val adapter = FiniteBnbAdapter(
                problem = problem,
                objective = objective,
                params = params,
                plan = plan,
                lpConfig = lpConfig,
                solveContext = solveContext,
                sink = sink,
                session = session,
                rootCpLevel = rootCpLevel,
                relaxation = relaxation,
                driver = driver,
                leafRealSolver = leafSolver,
                boundSupplier = boundSupplier,
                onLocalIncumbent = onLocalIncumbent,
                onDualBound = onDualBound,
            )
            return OpenOutcome.Ready(adapter)
        }
    }
}
