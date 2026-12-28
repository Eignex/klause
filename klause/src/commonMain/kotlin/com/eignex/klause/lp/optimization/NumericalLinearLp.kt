package com.eignex.klause.lp.optimization

import com.eignex.klause.lp.SOURCE_LP_ADMISSION_WORK
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpFunding
import com.eignex.klause.lp.SourceLpSparseAdmission
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpDecline
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.cut.RootCutInfeasible
import com.eignex.klause.lp.cut.RootCutPoint
import com.eignex.klause.lp.cut.RootCutStep
import com.eignex.klause.lp.cut.separateRootCuts
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.BnbProbeResult
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.FloatDeductionCertificate
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpModel
import com.eignex.klause.lp.engine.LpProjectionMeter
import com.eignex.klause.lp.engine.LpProjectionStop
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.lp.engine.probeColumn
import com.eignex.klause.lp.primal.LpDiveStep
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal interface NumericalPrimalLpScope {
    fun assertBoundsAndSolve(
        bounds: List<LpBoundAssertion>,
        iterationLimit: Int,
        stepStop: ExecutionControl,
    ): LpDiveStep

    fun appendRowAndSolve(
        row: LpScopedRow,
        bounds: List<LpBoundAssertion>,
        iterationLimit: Int,
        stepStop: ExecutionControl,
    ): LpDiveStep

    fun solveDistanceObjective(
        columnCosts: List<BigFraction>,
        iterationLimit: Int,
        stepStop: ExecutionControl,
    ): FloatLpResult?

    fun takeWitnessId(): Long
    fun takeRowId(): Long
    val scopeDepth: Int
}

internal sealed interface NumericalLinearLpResult {
    data object Infeasible : NumericalLinearLpResult
    data object Paused : NumericalLinearLpResult
    class Optimal(
        val bound: Double,
        val point: DoubleArray,
        val duals: DoubleArray = DoubleArray(0),
        val basis: Basis? = null,
        val iterations: Int = 0,
    ) : NumericalLinearLpResult
    data class Unbounded(
        val point: DoubleArray,
        val direction: DoubleArray,
        val iterations: Int = 0,
    ) : NumericalLinearLpResult
    data class Stopped(val termination: LpFloatTermination?) : NumericalLinearLpResult
}

// The sparse source model retains the assertion-free LP. A node changes only its integer sides.
internal class NumericalLinearLp(
    private val columns: List<ExactLpColumn>,
    private val costs: List<BigFraction>,
    private val budget: SourceLpBudget,
    private val policy: SparseSourceLpPolicy = SparseSourceLpPolicy(
        quantum = budget.lpTuning.sourceLpWorkQuantum,
        rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES,
    ),
) : AutoCloseable {
    private var region: Region? = null
    private var pendingQuery: Query? = null
    private var failedPrepareRows: List<ExactRationalInequality>? = null
    private var failedPrepareWork: Long = -1L
    private var stalledPrepareRetries: Int = 0
    private var callerPreparationDeclined = false
    private var preparationNeedsWork = false
    var preparations = 0L
        private set
    var reuses = 0L
        private set
    var rootCutRounds = 0
        private set
    var rootCutsAdded = 0
        private set
    private var nextCutRowId = 1_000_000L
    private var currentStop = ExecutionControl.Never
    private val stop = object : ExecutionControl() {
        override fun isCancelled(): Boolean = currentStop()
        override fun deadline() = currentStop.deadline()
        override val accounting get() = currentStop.accounting
    }

    private class Region(
        val rows: List<ExactRationalInequality>,
        val admission: SourceLpSparseAdmission,
        val solver: LpScopedSolver,
        val baseRowCount: Int,
    )

    private class Query(val bounds: List<LpBoundAssertion>) {
        var boundsInstalled = false
        var failedBoundsWork = -1L
        var stalledBoundsRetries = 0
        var allowance: LpFloatAllowance? = null
    }

    fun solve(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        warm: Basis? = null,
    ): NumericalLinearLpResult = consult(rows, bounds, cancellation, null, warm = warm)

    fun advance(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        quantum: Long,
        largerPreparationOfferPossible: Boolean,
    ): NumericalLinearLpResult = consult(rows, bounds, cancellation, quantum, largerPreparationOfferPossible)

    /**
     * Separate bounded root cuts through `lp/cut` ([ModelCutSeparator]) in float-only mode
     * (no exact certification) and re-solve warm-started.
     */
    fun separateRootCuts(
        rows: List<ExactRationalInequality>,
        initial: NumericalLinearLpResult.Optimal,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult {
        val retained = region?.takeIf { it.rows === rows } ?: return initial
        val workLimit = budget.funding?.availableWork?.let { minOf(it, budget.lpTuning.cut.rootCutWorkLimit) }
            ?: budget.lpTuning.cut.rootCutWorkLimit
        return retained.solver.separateRootCuts(
            initial = rootCutPoint(initial),
            maxRounds = budget.lpTuning.cut.defaultRootCutRounds,
            numericalMode = true,
            feasibilityTolerance = budget.context.feasibilityTolerance,
            stop = cancellation,
            nextRowId = { nextCutRowId++ },
            onModelCutWork = { units -> budget.observe(floatWork = units) },
            tuning = budget.lpTuning.cut,
            workLimit = workLimit,
            resolve = { round, point -> resolveRootCuts(retained, round.rows, point.basis, cancellation) },
        )
    }

    /**
     * Single bounded global cut round at a non-root tree node in float-only mode. Because `NumericalLinearLp`
     * installs each node's bounds over a flat depth-1 scope (`pop(0); push()`), only globally valid cuts are
     * appended (`scoped = false`), permanently strengthening all remaining tree nodes without creating retired rows
     * or invalidating warm bases on probes and children.
     */
    fun separateNodeCuts(
        rows: List<ExactRationalInequality>,
        initial: NumericalLinearLpResult.Optimal,
        maxCuts: Int,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult {
        if (maxCuts <= 0 || cancellation()) return initial
        val retained = region?.takeIf { it.rows === rows } ?: return initial
        return budget.resumeSparse(retained.admission, cancellation) { _, active ->
            currentStop = active
            val owner = retained.solver
            if (owner.state.depth <= 0 || owner.floatPaused || active()) return@resumeSparse initial
            if (owner.state.rows.activeCount > retained.baseRowCount + budget.lpTuning.cut.nodeCutMaxActiveCuts) {
                return@resumeSparse initial
            }
            val baseLimit = budget.lpTuning.cut.nodeCutWorkLimit
            if (baseLimit <= 0L) return@resumeSparse initial
            val workLimit = budget.funding?.availableWork?.let { minOf(it, baseLimit) } ?: baseLimit
            if (workLimit <= 0L) return@resumeSparse initial
            // Separate against `baseModel` (root bounds + global rows only) without tableau rows from the
            // node-bounded basis so every emitted cut is globally valid and can be appended permanently.
            val cuts = ModelCutSeparator.separate(
                exactModel = owner.state.baseModel,
                lpModel = null,
                basis = null,
                primal = initial.point,
                numericalMode = true,
                globalBoundsOnly = true,
                maxCuts = maxCuts,
                workLimit = workLimit,
                stop = active,
                onWork = { units -> budget.observe(floatWork = units) },
                feasibilityTolerance = budget.context.feasibilityTolerance,
                tuning = budget.lpTuning.cut,
            ).filter { it.global }
            if (cuts.isEmpty() || active()) return@resumeSparse initial
            val globalRows = cuts.map { it.toScopedRow(nextCutRowId++) }
            if (!owner.append(emptyList(), globalRows, scoped = false, token = active) || active()) {
                return@resumeSparse initial
            }
            val available = budget.funding?.availableWork ?: policy.floating?.work
            if (available != null && available <= 0L) return@resumeSparse initial
            val allowance = if (budget.funding != null) policy.funded(checkNotNull(available)) else policy.floating
            val warm = initial.basis?.adaptedTo(owner.state.model)
            val solved = if (warm != null) {
                owner.solveRefinementFloat(warm, active, allowance ?: LpFloatAllowance(0L, 0))
            } else {
                owner.solveFloat(warm = null, token = active, allowance = allowance)
            }
            budget.observe(floatWork = owner.lastMetrics.workOps)
            when (owner.lastFloatTermination) {
                LpFloatTermination.INFEASIBLE_CANDIDATE -> NumericalLinearLpResult.Infeasible
                LpFloatTermination.OPTIMAL_CANDIDATE -> solved?.second
                    ?.takeIf { it.optimal && it.objective.isFinite() }
                    ?.let {
                        NumericalLinearLpResult.Optimal(
                            it.objective, it.primal, it.duals, it.basis, owner.lastMetrics.pivots,
                        )
                    } ?: initial
                else -> initial
            }
        } ?: initial
    }

    private fun rootCutPoint(result: NumericalLinearLpResult.Optimal): RootCutPoint<NumericalLinearLpResult> =
        RootCutPoint(result, result.bound, result.point, result.basis)

    private fun resolveRootCuts(
        retained: Region,
        rows: List<LpScopedRow>,
        warmBasis: Basis?,
        cancellation: ExecutionControl,
    ): RootCutStep<NumericalLinearLpResult>? = budget.resumeSparse(retained.admission, cancellation) { _, active ->
        currentStop = active
        val owner = retained.solver
        val appended = owner.append(emptyList(), rows, scoped = false, token = active)
        if (!appended || active()) return@resumeSparse null
        rootCutsAdded += rows.size
        rootCutRounds++
        val available = budget.funding?.availableWork ?: policy.floating?.work
        if (available != null && available <= 0L) return@resumeSparse null
        val allowance = if (budget.funding != null) policy.funded(checkNotNull(available)) else policy.floating
        val warm = warmBasis?.adaptedTo(owner.state.model)
        val solved = if (warm != null) {
            owner.solveRefinementFloat(warm, active, allowance ?: LpFloatAllowance(0L, 0))
        } else {
            owner.solveFloat(warm = null, token = active, allowance = allowance)
        }
        budget.observe(floatWork = owner.lastMetrics.workOps)
        when (owner.lastFloatTermination) {
            LpFloatTermination.INFEASIBLE_CANDIDATE -> RootCutInfeasible(NumericalLinearLpResult.Infeasible)
            LpFloatTermination.OPTIMAL_CANDIDATE -> solved?.second
                ?.takeIf { it.optimal && it.objective.isFinite() }
                ?.let {
                    rootCutPoint(
                        NumericalLinearLpResult.Optimal(
                            it.objective, it.primal, it.duals, it.basis, owner.lastMetrics.pivots,
                        ),
                    )
                }
            else -> null
        }
    }

    /**
     * Pure-float reduced-cost certificate on the currently loaded working model (zero exact fallback).
     */
    fun floatReducedCostCertificate(
        rows: List<ExactRationalInequality>,
        duals: DoubleArray,
        cancellation: ExecutionControl,
    ): Pair<LpModel, FloatDeductionCertificate>? {
        val retained = if (cancellation()) null else region?.takeIf { it.rows === rows }
        if (retained == null) return null
        val funding = budget.funding
        val meter = LpProjectionMeter(
            workLimit = funding?.availableWork ?: Long.MAX_VALUE,
            allocationLimit = funding?.remainingAllocation ?: Long.MAX_VALUE,
            cancellation = cancellation,
        )
        return try {
            val working = retained.solver.state.ownerWorkingModel(meter)
            if (working == null) {
                null
            } else {
                val entries = (working.doubleView?.colPtr ?: working.csc.colPtr)[working.n].toLong()
                val work = 12L * entries + 20L * working.numVars.toLong() + 20L * working.m.toLong() + 64L
                val allocation = 24L * entries + 112L * working.numVars.toLong() + 96L * working.m.toLong() + 256L
                meter.reserve(work, allocation, matrix = false)
                FloatDeductionCertificate.of(
                    working, duals, feasibilityTolerance = budget.context.feasibilityTolerance,
                    cancellation = cancellation,
                    onWork = { repairWork -> meter.reserve(repairWork, 0L, matrix = false) },
                    retainCitations = false,
                )?.let { working to it }
            }
        } catch (_: LpProjectionStop) {
            null
        } finally {
            funding?.charge(0L, meter.allocation)
            budget.observe(floatWork = meter.work)
        }
    }

    /**
     * Assert additional tightened bounds at the current node's depth-1 scope so subsequent probes
     * on the same node see reduced-cost fixings. Returns `null` when skipped or declined.
     */
    fun assertNodeBounds(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
    ): LpBoundBatchResult? {
        val owner = if (bounds.isEmpty() || cancellation()) {
            null
        } else {
            region?.takeIf { it.rows === rows }?.solver?.takeIf { it.state.depth == 1 }
        }
        if (owner == null) return null
        val preparation = owner.metrics
        val stamped = bounds.map { it.copy(witness = nextCutRowId++, depth = 1) }
        return try {
            when (val res = owner.assertBounds(stamped, cancellation)) {
                is LpBoundBatchResult.Applied -> {
                    val conflict = owner.state.conflict
                    if (conflict != null) LpBoundBatchResult.Conflict(res.count, conflict) else res
                }
                else -> res
            }
        } finally {
            val total = owner.metrics
            budget.funding?.charge(0L, total.preparationAllocation - preparation.preparationAllocation)
            budget.observe(preparation = total.preparationWork - preparation.preparationWork)
        }
    }

    /**
     * Run a float-only primal heuristic inside a pushed scope of the retained `LpScopedSolver`,
     * restoring depth, objective, and compacting any temporary local row in `finally`.
     */
    fun <T> withPrimalScope(
        rows: List<ExactRationalInequality>,
        parentBasis: Basis?,
        cancellation: ExecutionControl,
        block: (NumericalPrimalLpScope) -> T?,
    ): T? {
        if (cancellation()) return null
        val retained = region?.takeIf { it.rows === rows } ?: return null
        return budget.resumeSparse(retained.admission, cancellation) { _, active ->
            currentStop = active
            val owner = retained.solver
            if (owner.state.depth <= 0 || owner.floatPaused || active()) return@resumeSparse null
            val savedDepth = owner.state.depth
            val savedObjective = owner.state.model.objective
            val preparation = owner.metrics
            if (!owner.push(active)) {
                val total = owner.metrics
                budget.funding?.charge(0L, total.preparationAllocation - preparation.preparationAllocation)
                budget.observe(preparation = total.preparationWork - preparation.preparationWork)
                return@resumeSparse null
            }
            var appendedRow = false
            var replacedObjective = false
            var liveFactors = true
            fun sideWork(): Long? {
                val available = budget.funding?.availableWork
                if (available != null && available <= 0L) return null
                val defaultWork = policy.floating?.work ?: 0L
                return if (available != null && defaultWork > 0L) {
                    minOf(available, defaultWork)
                } else {
                    available ?: defaultWork
                }
            }
            val scope = object : NumericalPrimalLpScope {
                override val scopeDepth: Int get() = owner.state.depth
                override fun takeWitnessId(): Long = nextCutRowId++
                override fun takeRowId(): Long = nextCutRowId++

                override fun assertBoundsAndSolve(
                    bounds: List<LpBoundAssertion>,
                    iterationLimit: Int,
                    stepStop: ExecutionControl,
                ): LpDiveStep {
                    if (stepStop() || iterationLimit <= 0) return LpDiveStep.Stopped
                    if (bounds.isNotEmpty()) {
                        val depth = owner.state.depth
                        val stamped = bounds.map { it.copy(depth = depth) }
                        when (owner.assertBounds(stamped, stepStop)) {
                            is LpBoundBatchResult.Declined -> return LpDiveStep.Stopped
                            is LpBoundBatchResult.Conflict -> return LpDiveStep.Infeasible
                            is LpBoundBatchResult.Applied -> if (owner.state.conflict != null) {
                                return LpDiveStep.Infeasible
                            }
                        }
                    }
                    val work = sideWork() ?: return LpDiveStep.Stopped
                    val warm = if (liveFactors) null else parentBasis?.adaptedTo(owner.state.model)
                    liveFactors = false
                    val attempt = owner.solveRefinementFloat(warm, stepStop, LpFloatAllowance(work, iterationLimit))
                    budget.observe(floatWork = owner.lastMetrics.workOps)
                    val term = owner.lastFloatTermination
                    liveFactors = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
                        term == LpFloatTermination.INFEASIBLE_CANDIDATE
                    return when (term) {
                        LpFloatTermination.OPTIMAL_CANDIDATE ->
                            attempt?.second?.takeIf { it.optimal && it.objective.isFinite() }
                                ?.let(LpDiveStep::Optimal) ?: LpDiveStep.Stopped
                        LpFloatTermination.INFEASIBLE_CANDIDATE -> LpDiveStep.Infeasible
                        else -> LpDiveStep.Stopped
                    }
                }

                override fun appendRowAndSolve(
                    row: LpScopedRow,
                    bounds: List<LpBoundAssertion>,
                    iterationLimit: Int,
                    stepStop: ExecutionControl,
                ): LpDiveStep {
                    if (stepStop() || iterationLimit <= 0) return LpDiveStep.Stopped
                    val stampedRow = if (row.id > owner.state.rows.lastId) {
                        row
                    } else {
                        LpScopedRow(
                            id = maxOf(owner.state.rows.lastId + 1L, nextCutRowId++),
                            terms = row.terms,
                            rhs = row.rhs,
                            logical = row.logical,
                            metadata = row.metadata,
                            cost = row.cost,
                        )
                    }
                    if (!owner.append(emptyList(), listOf(stampedRow), scoped = true, token = stepStop)) {
                        return LpDiveStep.Stopped
                    }
                    appendedRow = true
                    liveFactors = false
                    return assertBoundsAndSolve(bounds, iterationLimit, stepStop)
                }

                override fun solveDistanceObjective(
                    columnCosts: List<BigFraction>,
                    iterationLimit: Int,
                    stepStop: ExecutionControl,
                ): FloatLpResult? {
                    if (stepStop() || iterationLimit <= 0) return null
                    val totalVars = owner.state.model.numVars
                    val fullCosts = List(totalVars) { idx ->
                        if (idx < columnCosts.size) ExactLpNumber.of(columnCosts[idx]) else ExactLpNumber.of(0L)
                    }
                    val obj = ExactLpObjective(fullCosts)
                    if (!owner.replaceObjective(obj, stepStop)) return null
                    replacedObjective = true
                    liveFactors = false
                    val work = sideWork() ?: return null
                    val attempt = owner.solveRefinementFloat(null, stepStop, LpFloatAllowance(work, iterationLimit))
                    budget.observe(floatWork = owner.lastMetrics.workOps)
                    return if (owner.lastFloatTermination == LpFloatTermination.OPTIMAL_CANDIDATE) {
                        attempt?.second?.takeIf { it.optimal && it.objective.isFinite() }
                    } else {
                        null
                    }
                }
            }
            try {
                block(scope)
            } finally {
                owner.pop(savedDepth, ExecutionControl.Never)
                if (replacedObjective) {
                    val restoredCosts = List(owner.state.model.numVars) { idx ->
                        if (idx < savedObjective.size) savedObjective.cost(idx) else ExactLpNumber.of(0L)
                    }
                    owner.replaceObjective(ExactLpObjective(restoredCosts), ExecutionControl.Never)
                }
                if (appendedRow && owner.state.rows.retiredCount > 0) {
                    owner.compact(ExecutionControl.Never)
                }
                val total = owner.metrics
                budget.funding?.charge(0L, total.preparationAllocation - preparation.preparationAllocation)
                budget.observe(preparation = total.preparationWork - preparation.preparationWork)
            }
        }
    }

    /**
     * Warm-started float strong-branching probe of `x(column) <= floorValue` and `x(column) >= floorValue + 1`
     * capped at [iterationLimit] iterations per side. Runs zero exact certification.
     */
    fun probeColumn(
        rows: List<ExactRationalInequality>,
        column: Int,
        floorValue: Long,
        parentBasis: Basis?,
        iterationLimit: Int,
        cancellation: ExecutionControl,
    ): BnbProbeResult? {
        if (iterationLimit <= 0 || cancellation()) return null
        val retained = region?.takeIf { it.rows === rows } ?: return null
        var liveFactors = retained.solver.hasRetainedFactors
        return budget.resumeSparse(retained.admission, cancellation) { _, active ->
            currentStop = active
            retained.solver.probeColumn(
                column,
                floorValue,
                iterationLimit,
                active,
                nextWitness = { nextCutRowId++ },
                warmBasis = { model ->
                    val warm = if (liveFactors) null else parentBasis?.adaptedTo(model)
                    liveFactors = false
                    warm
                },
                workAllowance = {
                    val available = budget.funding?.availableWork
                    if (available != null && available <= 0L) null else available ?: policy.floating?.work ?: 0L
                },
                onSolved = { metrics ->
                    budget.observe(floatWork = metrics.workOps)
                    val term = retained.solver.lastFloatTermination
                    liveFactors = term == LpFloatTermination.OPTIMAL_CANDIDATE ||
                        term == LpFloatTermination.INFEASIBLE_CANDIDATE ||
                        ((term == LpFloatTermination.PIVOTS || term == LpFloatTermination.WORK) &&
                            retained.solver.hasRetainedFactors)
                },
            )
        }
    }

    private fun consult(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
        quantum: Long?,
        largerPreparationOfferPossible: Boolean = false,
        warm: Basis? = null,
    ): NumericalLinearLpResult {
        val funding = budget.funding
        val admissionWork = 2L * SOURCE_LP_ADMISSION_WORK
        val largerAdmissionPossible = quantum != null && funding?.canOfferMoreWork == true &&
            (largerPreparationOfferPossible || funding.availableWork < quantum)
        if (quantum != null && pendingQuery?.bounds !== bounds && funding != null &&
            funding.availableWork <= admissionWork && !cancellation()
        ) return if (largerAdmissionPossible && (largerPreparationOfferPossible || quantum > admissionWork)) {
            NumericalLinearLpResult.Paused
        } else NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
        var retained = region
        if (retained == null || retained.rows !== rows) {
            close()
            prepareRegion(rows, cancellation, quantum, funding, largerAdmissionPossible)?.let { return it }
            retained = requireNotNull(region)
        } else if (pendingQuery?.bounds !== bounds || quantum == null) {
            // Reserve a query even when the matrix and factors survive the branch.
            val reservation = budget.admitSparse(retained.admission.prepared, cancellation)
                ?: return NumericalLinearLpResult.Stopped(null)
            reservation.close()
            reuses++
        }
        val query = pendingQuery?.takeIf { it.bounds === bounds } ?: Query(bounds)
        val result = solve(retained, query, cancellation, quantum, largerPreparationOfferPossible, warm)
        pendingQuery = query.takeIf { result == NumericalLinearLpResult.Paused }
        return result
    }

    fun margin(
        rows: List<ExactRationalInequality>,
        bounds: List<LpBoundAssertion>,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult {
        val temporary = prepare(rows, List(costs.size) { BigFraction.ZERO }, margin = true, cancellation)
            ?: return declinedPreparation()
        return try {
            solve(temporary, Query(bounds), cancellation)
        } finally {
            retire(temporary)
        }
    }

    private fun prepare(
        rows: List<ExactRationalInequality>,
        costs: List<BigFraction>,
        margin: Boolean,
        cancellation: ExecutionControl,
    ): Region? {
        callerPreparationDeclined = false
        preparationNeedsWork = false
        val receipt = budget.admitSparse(cancellation) { active ->
            val work = minOf(policy.preparation.work, budget.funding?.availableWork ?: Long.MAX_VALUE)
            val restricted = policy.copy(preparation = policy.preparation.copy(work = work))
            SparseSourceLp.prepare(rows, columns, costs, BigFraction.ZERO, restricted, active, pointMargin = margin,
                funding = budget.funding).also { result ->
                callerPreparationDeclined = result.decline == SparseSourceLpDecline.CALLER_ALLOCATION ||
                    (result.decline == SparseSourceLpDecline.WORK && work < policy.preparation.work)
                preparationNeedsWork = result.decline == SparseSourceLpDecline.WORK && work < policy.preparation.work
            }
        } ?: return null
        preparations++
        val defaultAllowance = budget.funding?.totalRemainingWork?.takeIf { it > 0L }?.let(policy::funded)
            ?: policy.floating
        return Region(
            rows,
            receipt,
            LpScopedSolver(
                LpExactState(receipt.prepared.model),
                stop,
                context = budget.context,
                iterationLimit = defaultAllowance?.iterations ?: 0,
                workLimit = defaultAllowance?.work ?: 0L,
            ),
            receipt.prepared.model.m,
        )
    }

    private fun prepareRegion(
        rows: List<ExactRationalInequality>,
        cancellation: ExecutionControl,
        quantum: Long?,
        funding: SourceLpFunding?,
        largerAdmissionPossible: Boolean,
    ): NumericalLinearLpResult? {
        if (failedPrepareRows !== rows) {
            failedPrepareRows = rows
            failedPrepareWork = -1L
            stalledPrepareRetries = 0
        }
        val availableBefore = funding?.availableWork ?: Long.MAX_VALUE
        if (quantum != null && funding != null && failedPrepareWork >= 0L &&
            availableBefore <= failedPrepareWork && !cancellation()
        ) {
            stalledPrepareRetries++
            return if (largerAdmissionPossible && stalledPrepareRetries == 1) {
                NumericalLinearLpResult.Paused
            } else {
                declinedPreparation()
            }
        }
        val prepared = prepare(rows, costs, margin = false, cancellation)
        if (prepared != null) {
            failedPrepareRows = null
            failedPrepareWork = -1L
            stalledPrepareRetries = 0
            region = prepared
            return null
        }
        if (quantum != null && funding != null && preparationNeedsWork && !cancellation()) {
            failedPrepareWork = maxOf(failedPrepareWork, availableBefore)
            stalledPrepareRetries = 0
        }
        return if (quantum != null && preparationNeedsWork && largerAdmissionPossible && !cancellation()) {
            NumericalLinearLpResult.Paused
        } else {
            declinedPreparation()
        }
    }

    private fun declinedPreparation() = NumericalLinearLpResult.Stopped(
        LpFloatTermination.WORK.takeIf { callerPreparationDeclined },
    )

    private fun stalledBoundsResult(
        query: Query,
        funding: SourceLpFunding?,
        quantum: Long?,
        canPause: Boolean,
        largerPreparationOfferPossible: Boolean,
        cancellation: ExecutionControl,
    ): NumericalLinearLpResult? {
        if (quantum == null || funding == null || query.boundsInstalled || query.failedBoundsWork < 0L ||
            funding.availableWork - SOURCE_LP_ADMISSION_WORK > query.failedBoundsWork || cancellation()
        ) {
            return null
        }
        query.stalledBoundsRetries++
        return if (canPause && largerPreparationOfferPossible && query.stalledBoundsRetries == 1) {
            NumericalLinearLpResult.Paused
        } else {
            NumericalLinearLpResult.Stopped(null)
        }
    }

    private fun solve(
        region: Region,
        query: Query,
        cancellation: ExecutionControl,
        quantum: Long? = null,
        largerPreparationOfferPossible: Boolean = false,
        warm: Basis? = null,
    ): NumericalLinearLpResult {
        val funding = budget.funding
        val canPause = quantum != null && funding?.canOfferMoreWork == true
        stalledBoundsResult(query, funding, quantum, canPause, largerPreparationOfferPossible, cancellation)?.let {
            return it
        }
        if (quantum != null && funding != null &&
            funding.availableWork <= SOURCE_LP_ADMISSION_WORK && !cancellation()
        ) {
            return if (canPause && (largerPreparationOfferPossible || quantum > SOURCE_LP_ADMISSION_WORK)) {
                NumericalLinearLpResult.Paused
            } else NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
        }
        return budget.resumeSparse(region.admission, cancellation) { _, active ->
            currentStop = active
            val owner = region.solver
            val preparation = owner.metrics
            var floatWork = 0L
            try {
                val grant = funding?.let { LpCertificationGrant(it.availableWork, it.remainingAllocation) }
                val ready = when {
                    query.boundsInstalled && quantum != null -> true
                    quantum != null && grant != null -> owner.withinPreparation(grant) {
                        prepareBounds(owner, query.bounds, active)
                    }
                    else -> {
                        grant?.let(owner::restrictPreparation)
                        prepareBounds(owner, query.bounds, active)
                    }
                }
                if (!ready) {
                    val largerBoundsOfferPossible = largerPreparationOfferPossible ||
                        (quantum != null && grant != null && grant.work < quantum - SOURCE_LP_ADMISSION_WORK)
                    if (quantum != null && grant != null && !active()) {
                        query.failedBoundsWork = maxOf(query.failedBoundsWork, grant.work)
                        query.stalledBoundsRetries = 0
                    }
                    return@resumeSparse if (canPause && largerBoundsOfferPossible && !active()) {
                        NumericalLinearLpResult.Paused
                    } else NumericalLinearLpResult.Stopped(null)
                }
                query.boundsInstalled = true
                val prepared = owner.metrics.preparationWork - preparation.preparationWork
                val available = funding?.availableWork?.minus(prepared)?.coerceAtLeast(0L) ?: policy.floating?.work
                if (available != null && available == 0L) {
                    return@resumeSparse if (canPause && !active()) NumericalLinearLpResult.Paused
                    else NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
                }
                val allowance = if (funding == null) {
                    policy.floating
                } else if (quantum == null) {
                    policy.funded(checkNotNull(available))
                } else {
                    query.allowance ?: policy.funded(
                        (funding.totalRemainingWork - prepared).coerceAtLeast(checkNotNull(available)),
                    ).also { query.allowance = it }
                }
                val effectiveWarm = if (quantum == null) warm?.adaptedTo(owner.state.model) else null
                var solved = if (quantum == null) {
                    if (effectiveWarm != null) {
                        owner.solveRefinementFloat(effectiveWarm, active, allowance ?: LpFloatAllowance(0L, 0))
                    } else {
                        owner.solveFloat(warm = null, token = active, allowance = allowance)
                    }
                } else owner.advanceFloat(
                    if (available != null) minOf(quantum, available) else quantum,
                    allowance,
                    token = active,
                )
                floatWork = owner.lastMetrics.workOps
                var pivots = owner.lastMetrics.pivots
                if (quantum == null && effectiveWarm != null && shouldRetryCold(owner, active)) {
                    val rem = funding?.availableWork?.minus(prepared + floatWork)?.coerceAtLeast(0L)
                        ?: policy.floating?.work
                    if (rem == null || rem > 0L) {
                        val retryAllowance = if (funding == null) policy.floating else policy.funded(checkNotNull(rem))
                        solved = owner.solveFloat(warm = null, token = active, allowance = retryAllowance)
                        floatWork += owner.lastMetrics.workOps
                        pivots += owner.lastMetrics.pivots
                    }
                }
                if (owner.floatPaused) return@resumeSparse NumericalLinearLpResult.Paused
                val termination = owner.lastFloatTermination
                when (termination) {
                    LpFloatTermination.INFEASIBLE_CANDIDATE -> NumericalLinearLpResult.Infeasible
                    LpFloatTermination.OPTIMAL_CANDIDATE -> solved?.second
                        ?.takeIf { it.optimal && it.objective.isFinite() }
                        ?.let {
                            NumericalLinearLpResult.Optimal(
                                it.objective, it.primal, it.duals, it.basis, pivots,
                            )
                        }
                    LpFloatTermination.UNBOUNDED_CANDIDATE -> solved?.first?.floatRecession
                        ?.let { NumericalLinearLpResult.Unbounded(it.point.primal, it.direction, pivots) }
                    else -> NumericalLinearLpResult.Stopped(termination)
                }
            } finally {
                val total = owner.metrics
                funding?.charge(0L, total.preparationAllocation - preparation.preparationAllocation)
                budget.observe(preparation = total.preparationWork - preparation.preparationWork, floatWork = floatWork)
            }
        } ?: NumericalLinearLpResult.Stopped(null)
    }

    private fun shouldRetryCold(owner: LpScopedSolver, active: ExecutionControl): Boolean =
        !active() && !owner.floatPaused && when (owner.lastFloatTermination) {
            LpFloatTermination.OPTIMAL_CANDIDATE,
            LpFloatTermination.INFEASIBLE_CANDIDATE,
            LpFloatTermination.UNBOUNDED_CANDIDATE,
            LpFloatTermination.CANCELLED,
            LpFloatTermination.WORK,
            LpFloatTermination.PIVOTS,
            -> false
            else -> true
        }

    private fun prepareBounds(owner: LpScopedSolver, bounds: List<LpBoundAssertion>, token: ExecutionControl): Boolean {
        if (!owner.pop(0, token)) return false
        if (owner.state.rows.retiredCount > 0 && !owner.compact(token)) return false
        return owner.push(token) &&
            owner.assertBounds(bounds, token) is LpBoundBatchResult.Applied && owner.prepare(token)
    }

    private fun retire(region: Region) {
        region.admission.close()
        budget.closeOwner(region.solver)
    }

    override fun close() {
        region?.let(::retire)
        region = null
        pendingQuery = null
    }
}
