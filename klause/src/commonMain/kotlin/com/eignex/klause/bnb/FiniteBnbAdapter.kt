package com.eignex.klause.bnb

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.factor.arithmetic.Linear
import com.eignex.klause.ir.LinearOp
import com.eignex.klause.ir.Lit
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
import com.eignex.klause.solver.incumbent.Verification
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.result.LpRoute
import com.eignex.klause.solver.result.SolveStatsSink
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.solver.validation.FiniteSourceAcceptance
import com.eignex.klause.solver.validation.verifyRealCoordinates
import com.eignex.klause.theory.requiresRealCompletionSearch
import com.eignex.klause.theory.statesRealChoices
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs
import kotlin.math.floor
import kotlin.math.nextUp
import kotlin.math.round

// Pluggable finite-domain propagation and LP adapter for `BnbEngine`.
//
// Bridges `PropagationSession`, `CpToLpRelaxation`, `BnbNodeLpDriver`, unified `lp/cut` separators,
// reduced-cost fixing, LP-guided rounding heuristics, and `LeafRealSolver` onto the modular B&B engine.
// In numerical mode (`solveContext.numericalDeductions == true`), performs zero exact certification.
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
    private val conditionalRows: BnbConditionalRows,
    private val boundSupplier: () -> Double,
    private val onLocalIncumbent: (Sample, Double) -> Unit,
    private val onDualBound: (Double) -> Unit,
) : BnbNodeAdapter, AutoCloseable {

    private val cpSyncedPath = ArrayList<BnbNode>()
    private val cpNodeLevels = ArrayList<Int>()

    // Conditional rows the LP carries for the synced path, with how many of them each path node leaves standing.
    private val bindingRows = IntArrayList()
    private val isBinding = BooleanArray(conditionalRows.rows.size)
    private val cpNodeBindingRows = IntArrayList()
    private val discreteRows = BnbDiscreteRows(problem)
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
    val totalLpWork: Long
        get() = saturatedAdd(sink.lp.totalWork, driver.probeLpWork)
    val propagationWork: Long
        get() = session.work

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
        cpNodeBindingRows.truncateTo(cpSyncedPath.size)
        val standing = if (lcaIdx == 0) 0 else cpNodeBindingRows[lcaIdx - 1]
        for (at in standing until bindingRows.size) isBinding[bindingRows[at]] = false
        bindingRows.truncateTo(standing)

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
            cpNodeBindingRows.add(bindingRows.size)
        }

        // 2. Sync LP solver via LCA first so its bounds reflect `node`, not the previous sibling.
        val synced = driver.syncTo(node, stop = stop)
            ?: return BnbPropagationOutcome.Indeterminate(
                if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
            )
        if (!synced) return BnbPropagationOutcome.Infeasible()

        // 3. Collect tightened finite-domain bounds from PropagationSession relative to `node`'s LP model.
        val extraBounds = collectTightenedCpBounds()
        val newRows = newlyBindingRows()
        if (extraBounds.isNotEmpty() || newRows.isNotEmpty()) {
            when (driver.applyNodeEdits(extraBounds, newRows.map { conditionalRows.rows[it].scoped() }, stop)) {
                true -> if (newRows.isNotEmpty()) {
                    for (index in newRows) {
                        isBinding[index] = true
                        bindingRows.add(index)
                    }
                    cpNodeBindingRows[cpNodeBindingRows.size - 1] = bindingRows.size
                }
                false -> return BnbPropagationOutcome.Infeasible()
                null -> return BnbPropagationOutcome.Indeterminate(
                    if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                )
            }
        }
        return BnbPropagationOutcome.Consistent(extraBounds)
    }

    private fun applyCpStep(step: BnbNode): Boolean {
        for (change in step.boundChanges) {
            val col = change.column
            if (col !in relaxation.colVarId.indices) continue
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val boundVal = change.bound.value
            val res = if (relaxation.colIsBool[col]) {
                val desired = if (change.upper) {
                    val zero = BigFraction.ZERO
                    val one = BigFraction.ONE
                    when {
                        boundVal < zero || (change.strict && boundVal == zero) ->
                            return false
                        boundVal < one || (change.strict && boundVal == one) -> false
                        else -> continue
                    }
                } else {
                    val zero = BigFraction.ZERO
                    val one = BigFraction.ONE
                    when {
                        boundVal > one || (change.strict && boundVal == one) ->
                            return false
                        boundVal > zero || (change.strict && boundVal == zero) -> true
                        else -> continue
                    }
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
                    val exactFloor = boundVal.floorLongOrNull()
                    val isExactInt = boundVal.isInteger
                    val hi = when {
                        exactFloor != null -> if (change.strict && isExactInt) {
                            if (exactFloor == Long.MIN_VALUE) return false else exactFloor - 1L
                        } else exactFloor
                        boundVal.signum() < 0 -> return false
                        else -> dom.max
                    }
                    when {
                        hi < dom.min -> PropagationResult.Unsat()
                        hi >= dom.max -> PropagationResult.Implied.EMPTY
                        else -> session.pinIntAtMost(v, hi)
                    }
                } else {
                    val exactCeil = boundVal.ceilLongOrNull()
                    val isExactInt = boundVal.isInteger
                    val lo = when {
                        exactCeil != null -> if (change.strict && isExactInt) {
                            if (exactCeil == Long.MAX_VALUE) return false else exactCeil + 1L
                        } else exactCeil
                        boundVal.signum() > 0 -> return false
                        else -> dom.min
                    }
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

    private fun newlyBindingRows(): List<Int> = conditionalRows.rows.indices.filter { index ->
        val row = conditionalRows.rows[index]
        !isBinding[index] && !row.statedByRelaxation && row.op != LinearOp.NE && guardValue(row) == true
    }

    private fun guardValue(row: BnbConditionalRows.Row): Boolean? =
        if (row.guard == Lit.NONE) true
        else session.boolValue(Lit.variable(row.guard))?.let { Lit.evaluate(row.guard, it) }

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
                val ray = driver.lastFloatRecession?.direction ?: DoubleArray(numColumns)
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
        primal = floatRes?.primal ?: DoubleArray(0),
        duals = DoubleArray(0),
        basis = null,
        iterations = iters,
        isFallback = true,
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
            val exact = BigFraction.ofDouble(tight)?.plus(BigFraction.ofLong(relaxation.objectiveConstant))
            if (exact != null) {
                return (exact.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY) to exact
            }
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
                fullExact.ceilLongOrNull()?.let(BigFraction::ofLong) ?: fullExact
            } else fullExact
            return (rounded.lowerBoundDouble() ?: Double.NEGATIVE_INFINITY) to rounded
        }
        return Double.NEGATIVE_INFINITY to null
    }

    // Bounded root cut rounds through unified `lp/cut` (structural separators + `ModelCutSeparator`
    // Gomory/MIR/c-MIR/`{0, 1/2}`), appending global cuts permanently to `driver.solver` and
    // re-solving warm-started.
    @Suppress("CyclomaticComplexMethod", "LongMethod")
    override fun separateRootCuts(
        node: BnbNode,
        initial: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbNodeLpResult {
        if (rootCutsApplied || !lpConfig.resolved(LpTechnique.CUTS) || stop()) return initial
        rootCutsApplied = true
        // Cap root cut separation to 40% of remaining slice time so rounding heuristics and branching
        // still get budget inside portfolio slices.
        val cutStop = stop.shorten(ROOT_CUT_SLICE_FRACTION)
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
            if (cutStop() || totalCutWork >= ROOT_CUT_WORK_LIMIT || totalCutsAdded >= MAX_ROOT_CUTS) break
            val workingModel = driver.solver.state.ownerWorkingModel() ?: break
            val exactModel = driver.solver.state.model
            val curRel = relaxation.withModel(workingModel)
            relaxation = curRel

            val scopedRows = ArrayList<LpScopedRow>()
            // A conditional row that binds at the root takes ids too.
            nextCutRowId = maxOf(nextCutRowId, driver.solver.state.rows.lastId + 1L)
            var candidatesSeen = 0

            // 1. Structural separators from lp/cut (KnapsackCover, Clique, AggregationMir, FlowCover, etc.)
            if (structuralSeparators.isNotEmpty() && !cutStop()) {
                val ctx = CutContext(problem, curRel, current.primal, session, cutStop) { w -> totalCutWork += w }
                val structural = ArrayList<Cut>()
                for (sep in structuralSeparators) {
                    if (cutStop() || totalCutWork >= ROOT_CUT_WORK_LIMIT) break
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
            if (!cutStop() && totalCutWork < ROOT_CUT_WORK_LIMIT) {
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
                    stop = cutStop,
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

            val appended = driver.solver.append(emptyList(), scopedRows, scoped = false, token = cutStop)
            if (!appended || cutStop()) break
            totalCutsAdded += scopedRows.size
            rootCutsAddedCount += scopedRows.size
            rootCutRoundsRun++
            sink.lp.observeCuts(scopedRows.size)
            sink.lp.observeCutAccounting(candidatesSeen, scopedRows.size, totalCutsAdded)

            // Re-solve warm-started from the previous optimal basis (extended with new cut slacks).
            sink.lp.observeSolve()
            val (term, floatRes) = driver.solveCurrentFloat(node, current.basis, cutStop)
            val metrics = driver.solver.lastMetrics
            sink.lp.observeEngineCost(LpRoute.ROOT, metrics)
            val nextRes = interpretLpResult(node, term, floatRes, metrics.pivots, cutStop)
            when (nextRes) {
                is BnbNodeLpResult.Infeasible -> return nextRes
                is BnbNodeLpResult.Optimal -> {
                    if (nextRes.isFallback) break
                    val prevObj = current.objective
                    val gain = nextRes.objective - prevObj
                    current = nextRes
                    val scale = maxOf(1.0, abs(prevObj))
                    if (gain <= CUT_TAILING_OFF_RELATIVE * scale) {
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
            if (flip) ExactLpNumber.of(BigFraction.ofLong(c).negated()) else ExactLpNumber.of(c)
        }
        val rhs = if (flip) ExactLpNumber.of(BigFraction.ofLong(cut.rhs).negated()) else ExactLpNumber.of(cut.rhs)
        val zero = ExactLpSide(ExactLpNumber.of(0L))
        val slackBounds = if (cut.rel == Relation.EQ) {
            ExactLpBounds(lower = zero, upper = zero)
        } else {
            ExactLpBounds(lower = zero)
        }
        val slack = ExactLpColumn(slackBounds, integral = false)
        return LpScopedRow(id, rowTerms, rhs, slack, ExactLpRow(global = cut.global))
    }

    override fun applyReducedCostFixing(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        cutoff: Double,
        stop: ExecutionControl,
    ): BnbPropagationOutcome {
        if (!numericalMode || result.isFallback || !cutoff.isFinite() || stop()) {
            return BnbPropagationOutcome.Consistent()
        }
        val workingModel = driver.solver.state.ownerWorkingModel() ?: return BnbPropagationOutcome.Consistent()
        val cert = FloatDeductionCertificate.of(workingModel, result.duals)
            ?: return BnbPropagationOutcome.Consistent()
        val unroundedBound = cert.lowerBound + objectiveConstant
        if (!unroundedBound.isFinite()) return BnbPropagationOutcome.Consistent()
        val gap = cutoff - unroundedBound
        if (gap < -REDUCED_COST_FIXING_TOLERANCE) return BnbPropagationOutcome.Infeasible()
        val safeGap = maxOf(0.0, gap)
        val n = minOf(workingModel.n, relaxation.colVarId.size)
        val tightened = ArrayList<BnbBoundChange>()
        val savedLevel = session.decisionLevel

        for (col in 0 until n) {
            // An interrupted pin leaves an unfinished domain mutation, which admits no further pin.
            if (session.fixpointCancelled) break
            val v = relaxation.colVarId[col]
            if (v < 0 || relaxation.colRealId[col] >= 0) continue
            val rc = cert.reducedCost(col)
            if (!rc.isFinite() || abs(rc) <= REDUCED_COST_FIXING_TOLERANCE) continue
            val moveLimit = safeGap / abs(rc)
            if (!moveLimit.isFinite()) continue
            val intMove = floor(moveLimit.nextUp() + REDUCED_COST_FIXING_SAFETY).toLong()
            if (intMove < 0L) continue
            if (relaxation.colIsBool[col]) {
                if (session.boolValue(v) != null) continue
                if (rc > 0.0 && intMove == 0L) {
                    if (session.pinBool(v, false) is PropagationResult.Unsat) {
                        session.popToLevel(savedLevel)
                        return BnbPropagationOutcome.Infeasible()
                    }
                    tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(0L)))
                    sink.lp.observeFix()
                } else if (rc < 0.0 && intMove == 0L) {
                    if (session.pinBool(v, true) is PropagationResult.Unsat) {
                        session.popToLevel(savedLevel)
                        return BnbPropagationOutcome.Infeasible()
                    }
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
                            session.popToLevel(savedLevel)
                            return BnbPropagationOutcome.Infeasible()
                        }
                        tightened.add(BnbBoundChange(col, upper = true, ExactLpNumber.of(newMax)))
                        sink.lp.observeFix()
                    }
                } else if (rc < 0.0) {
                    val newMin = if (dom.max < Long.MIN_VALUE + intMove) Long.MIN_VALUE else dom.max - intMove
                    if (newMin > dom.min) {
                        if (session.pinIntAtLeast(v, newMin) is PropagationResult.Unsat) {
                            session.popToLevel(savedLevel)
                            return BnbPropagationOutcome.Infeasible()
                        }
                        tightened.add(BnbBoundChange(col, upper = false, ExactLpNumber.of(newMin)))
                        sink.lp.observeFix()
                    }
                }
            }
        }
        if (session.fixpointCancelled) {
            session.popToLevel(savedLevel)
            return BnbPropagationOutcome.Indeterminate(TerminationReason.Cancelled)
        }
        if (tightened.isNotEmpty()) {
            when (driver.applyNodeEdits(tightened, emptyList(), stop)) {
                true -> {
                    // Update recorded CP level for the current node so backtracking restores reduced-cost fixes too.
                    if (!cpNodeLevels.isEmpty()) {
                        cpNodeLevels[cpNodeLevels.size - 1] = session.decisionLevel
                    }
                    return BnbPropagationOutcome.Consistent(tightened, dualBoundCap = cutoff)
                }
                false -> {
                    session.popToLevel(savedLevel)
                    return BnbPropagationOutcome.Infeasible()
                }
                null -> {
                    session.popToLevel(savedLevel)
                    return BnbPropagationOutcome.Indeterminate(
                        if (stop()) TerminationReason.Cancelled else TerminationReason.BudgetExhausted,
                    )
                }
            }
        }
        return BnbPropagationOutcome.Consistent()
    }

    override fun probeColumn(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        column: Int,
        floorValue: Long,
        iterationLimit: Int,
        stop: ExecutionControl,
    ): BnbProbeResult? {
        val raw = driver.probeColumnFloat(column, floorValue, result.basis, iterationLimit, stop) ?: return null
        if (objectiveConstant == 0.0) return raw
        return BnbProbeResult(
            down = raw.down.copy(objective = raw.down.objective?.plus(objectiveConstant)),
            up = raw.up.copy(objective = raw.up.objective?.plus(objectiveConstant)),
        )
    }

    override fun checkPrimalPoint(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbIncumbentCheck {
        if (result.isFallback) {
            if (stop()) return BnbIncumbentCheck.Paused
            findUnfixedCpBranch()?.let { return BnbIncumbentCheck.NeedsBranching(it) }
            return when (val outcome = completeAndScoreSample(stop)) {
                is LeafOutcome.Feasible -> outcome.check.copy(canCloseLeaf = outcome.optimalCompletion)
                LeafOutcome.Infeasible -> BnbIncumbentCheck.Infeasible
                LeafOutcome.Paused -> BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> BnbIncumbentCheck.Indeterminate(outcome.reason)
            }
        }

        // Propagation or reduced-cost fixing may already have fixed every discrete variable in session,
        // even when the pre-fixing LP primal vector still has fractional entries.
        if (allDiscreteFixed()) {
            val verifyStop = if (hasReals) stop else params.cancellation
            return when (val outcome = completeAndScoreSample(verifyStop)) {
                is LeafOutcome.Feasible -> outcome.check.copy(canCloseLeaf = outcome.optimalCompletion)
                LeafOutcome.Infeasible -> BnbIncumbentCheck.Infeasible
                LeafOutcome.Paused -> BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> BnbIncumbentCheck.Indeterminate(outcome.reason)
            }
        }

        val allLpDiscreteIntegral = isLpDiscreteIntegral(result.primal)
        if (allLpDiscreteIntegral) {
            val verifyStop = if (hasReals) stop else params.cancellation
            when (val outcome = tryVerifyRoundedPoint(result.primal, verifyStop)) {
                is LeafOutcome.Feasible -> {
                    val fixedLeaf = allDiscreteFixed() && outcome.optimalCompletion
                    val numLpOptimal = numericalMode && outcome.optimalCompletion && result.objective.isFinite() &&
                        outcome.check.objective <= result.objective + BNB_INTEGRALITY_TOLERANCE
                    return outcome.check.copy(canCloseLeaf = fixedLeaf || numLpOptimal)
                }
                LeafOutcome.Paused -> return BnbIncumbentCheck.Paused
                is LeafOutcome.Indeterminate -> return BnbIncumbentCheck.Indeterminate(outcome.reason)
                LeafOutcome.Infeasible -> {
                    // LP discrete columns are integral, but either a CP variable outside LP is unfixed
                    // or a hole/factor rejected the rounded point -> branch on the row it violates, else on an
                    // unfixed CP variable.
                    (violatedRowBranch(result.primal) ?: findUnfixedCpBranch())
                        ?.let { return BnbIncumbentCheck.NeedsBranching(it) }
                    return BnbIncumbentCheck.Infeasible
                }
            }
        }

        // Fractional LP point: periodically run a fast LP-guided rounding dive to find strong incumbents early.
        if (!stop() && (node.depth <= 4 || (roundingAttempts++ % ROUNDING_CADENCE == 0L))) {
            val rounded = tryRoundingHeuristic(result.primal, stop)
            if (rounded != null) {
                return rounded
            }
        }
        return BnbIncumbentCheck.NeedsBranching(null)
    }

    override fun fallbackBranch(
        node: BnbNode,
        result: BnbNodeLpResult.Optimal,
        stop: ExecutionControl,
    ): BnbBranch? =
        (if (result.isFallback) null else violatedRowBranch(result.primal)) ?: findUnfixedCpBranch()

    // The row of an open guard may be what bounds the objective, so settle that guard before giving up on the node.
    override fun onUnboundedRelaxation(
        node: BnbNode,
        result: BnbNodeLpResult.Unbounded,
        stop: ExecutionControl,
    ): BnbBranch? = conditionalRows.rows
        .firstOrNull { !it.statedByRelaxation && guardValue(it) == null && it.blocks(result.direction) }
        ?.let { boolBranch(Lit.variable(it.guard), preferred = Lit.isPositive(it.guard)) }

    private fun violatedRowBranch(primal: DoubleArray): BnbBranch? {
        for (row in conditionalRows.rows) {
            val guard = guardValue(row)
            if (guard == false || !row.violatedAt(primal)) continue
            if (guard == null) {
                val id = Lit.variable(row.guard)
                val column = relaxation.boolColOf[id]
                val taken = column < 0 || Lit.evaluate(row.guard, primal[column] >= 0.5)
                if (taken) return boolBranch(id, preferred = Lit.isPositive(row.guard))
            } else if (row.splits && cpSyncedPath.none { (it.adapterState as? SideSplit)?.row === row }) {
                val split = SideSplit(row)
                return BnbBranch(listOf(
                    BnbBranchChild(localRows = listOf(row.below()), adapterState = split, preferred = true),
                    BnbBranchChild(localRows = listOf(row.above()), adapterState = split),
                ), BnbBranchSource.ADAPTER)
            }
        }
        return null
    }

    private sealed interface LeafOutcome {
        data class Feasible(
            val check: BnbIncumbentCheck.Feasible,
            val optimalCompletion: Boolean = true,
        ) : LeafOutcome
        data object Infeasible : LeafOutcome
        data object Paused : LeafOutcome
        data class Indeterminate(val reason: TerminationReason) : LeafOutcome
    }

    private fun isLpDiscreteIntegral(primal: DoubleArray): Boolean {
        val limit = minOf(primal.size, relaxation.colVarId.size)
        if (limit == 0 && relaxation.colVarId.isNotEmpty()) return false
        for (col in 0 until limit) {
            if (columnKind(col) == BnbColumnKind.REAL) continue
            val v = primal[col]
            if (!v.isFinite()) return false
            if (abs(v - round(v)) > BNB_INTEGRALITY_TOLERANCE) return false
        }
        return true
    }

    private fun tryVerifyRoundedPoint(primal: DoubleArray, stop: ExecutionControl): LeafOutcome {
        val savedLevel = session.decisionLevel
        try {
            val limit = minOf(primal.size, relaxation.colVarId.size)
            for (col in 0 until limit) {
                if (stop()) return LeafOutcome.Paused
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
                if (res is PropagationResult.Unsat) return LeafOutcome.Infeasible
            }
            // Pin any remaining unfixed discrete CP variables (e.g. auxiliary/objective vars outside LP) if trivial.
            for (b in 0 until problem.numBoolVars) {
                if (stop()) return LeafOutcome.Paused
                if (session.boolValue(b) == null) {
                    if (session.pinBool(b, false) is PropagationResult.Unsat) return LeafOutcome.Infeasible
                }
            }
            for (i in 0 until problem.numIntVars) {
                if (stop()) return LeafOutcome.Paused
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return LeafOutcome.Infeasible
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
                if (stop()) return null
                if (session.boolValue(b) == null) {
                    var r = session.pinBool(b, false)
                    if (r is PropagationResult.Unsat) {
                        r = session.pinBool(b, true)
                        if (r is PropagationResult.Unsat) return null
                    }
                }
            }
            for (i in 0 until problem.numIntVars) {
                if (stop()) return null
                val dom = session.intDomain(i)
                if (!dom.isFixed) {
                    if (session.pinInt(i, dom.min) is PropagationResult.Unsat) return null
                }
            }
            return (completeAndScoreSample(stop) as? LeafOutcome.Feasible)?.check
        } finally {
            session.popToLevel(savedLevel)
        }
    }

    private fun completeAndScoreSample(stop: ExecutionControl): LeafOutcome {
        if (stop()) return LeafOutcome.Paused
        val bools = BooleanArray(problem.numBoolVars) { session.boolValue(it) ?: return LeafOutcome.Infeasible }
        val ints = LongArray(problem.numIntVars) {
            val d = session.intDomain(it)
            if (!d.isFixed) return LeafOutcome.Infeasible
            d.min
        }
        var sample = Sample(bools, ints)
        var optimalCompletion = true
        if (hasReals) {
            val leaf = leafRealSolver?.solve(sample, stop, params.toleranceCheck)
                ?: return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            when (leaf.verdict) {
                LpVerdict.ATTAINED_OPTIMUM, LpVerdict.TOLERANCE_OPTIMUM -> optimalCompletion = true
                LpVerdict.FEASIBLE -> optimalCompletion = false
                LpVerdict.INFEASIBLE -> return LeafOutcome.Infeasible
                LpVerdict.UNBOUNDED -> return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
                else -> return if (stop()) {
                    LeafOutcome.Paused
                } else {
                    LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                }
            }
            if (leaf.toleranceCompletion && params.toleranceCheck == null) {
                return LeafOutcome.Indeterminate(TerminationReason.Unsupported)
            }
            sample = sample.copy(reals = leaf.reals, exactReals = leaf.exactReals)
            val tolerated = leaf.toleranceCompletion && params.toleranceCheck?.invoke(sample) == true
            if (problem.factorProjections?.requiresRealSourceCheck == true && !tolerated) {
                when (verifyRealCoordinates(problem, sample, stop)) {
                    is Verification.Accepted -> Unit
                    is Verification.Rejected -> return LeafOutcome.Infeasible
                    is Verification.Indeterminate -> return if (stop()) {
                        LeafOutcome.Paused
                    } else {
                        LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
                    }
                }
            }
        }
        // Source acceptance reads every row under its own tolerance.
        val accepted = params.toleranceCheck?.invoke(sample) ?: discreteRows.hold(sample, numericalMode)
        if (!accepted) return LeafOutcome.Infeasible
        val exactObj = (params.toleranceCheck as? FiniteSourceAcceptance)?.objective?.invoke(sample)
            ?: if (!numericalMode && integralObjective) exactIntegralObjective(sample) else null
        val objDouble = exactObj?.toDouble() ?: objective.evaluate(sample)
        if (!objDouble.isFinite()) return LeafOutcome.Indeterminate(TerminationReason.RepresentationDeclined)
        return LeafOutcome.Feasible(BnbIncumbentCheck.Feasible(objDouble, exactObj, sample), optimalCompletion)
    }

    private fun exactIntegralObjective(sample: Sample): BigFraction {
        var total = BigFraction.ofLong(objective.constant)
        val bw = objective.boolWeightValues
        for (i in bw.indices) {
            if (i < sample.bools.size && sample.bools[i] && bw[i] != 0L) {
                total += BigFraction.ofLong(bw[i])
            }
        }
        val ic = objective.intCoefficientValues
        for (i in ic.indices) {
            if (i < sample.ints.size && ic[i] != 0L && sample.ints[i] != 0L) {
                total += BigFraction.ofLong(ic[i]) * BigFraction.ofLong(sample.ints[i])
            }
        }
        return total
    }

    private fun allDiscreteFixed(): Boolean {
        for (b in 0 until problem.numBoolVars) {
            if (session.boolValue(b) == null) return false
        }
        for (i in 0 until problem.numIntVars) {
            if (!session.intDomain(i).isFixed) return false
        }
        return true
    }

    private fun boolBranch(id: Int, preferred: Boolean): BnbBranch {
        val col = relaxation.boolColOf[id]
        val children = listOf(false, true).map { value ->
            BnbBranchChild(
                boundChanges = if (col < 0) emptyList()
                else listOf(BnbBoundChange(col, upper = !value, ExactLpNumber.of(if (value) 1L else 0L))),
                adapterState = CpBranchAction.BoolPin(id, value),
                preferred = value == preferred,
            )
        }
        return BnbBranch(children, BnbBranchSource.ADAPTER, col)
    }

    private fun findUnfixedCpBranch(): BnbBranch? {
        for (b in 0 until problem.numBoolVars) {
            if (session.boolValue(b) == null) return boolBranch(b, preferred = false)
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

    // Marks a chosen side. Past 2^53 the LP cannot tell the side from the excluded value, so splitting again would
    // repeat the same point.
    private class SideSplit(val row: BnbConditionalRows.Row)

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
        private const val ROUNDING_CADENCE = 8L
        private const val DEFAULT_ROOT_CUT_ROUNDS = 6
        private const val AGGRESSIVE_ROOT_CUT_ROUNDS = 10
        private const val MAX_CUTS_PER_ROUND = 24
        private const val MAX_ROOT_CUTS = 128
        private const val ROOT_CUT_WORK_LIMIT = 2_000_000L
        private const val ROOT_ROUND_WORK_LIMIT = 400_000L
        private const val ROOT_CUT_SLICE_FRACTION = 0.4

        // Attempt to open a `FiniteBnbAdapter` for `problem` + `objective`. Distinguishes proven root
        // infeasibility from models whose LP relaxation cannot be emitted.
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
                coveredFactors = problem.factors.indices.filter { id ->
                    (problem.factors[id] as? Linear)?.let(BnbConditionalRows::isConditional) == true
                }.toIntArray(),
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
            val conditionalRows = BnbConditionalRows.of(problem, relaxation, stop) ?: run {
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
                conditionalRows = conditionalRows,
                boundSupplier = boundSupplier,
                onLocalIncumbent = onLocalIncumbent,
                onDualBound = onDualBound,
            )
            return OpenOutcome.Ready(adapter)
        }
    }
}
