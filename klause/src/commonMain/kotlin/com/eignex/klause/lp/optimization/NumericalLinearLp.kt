package com.eignex.klause.lp.optimization

import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.bnb.BnbProbeSide
import com.eignex.klause.lp.SOURCE_LP_ADMISSION_WORK
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpSparseAdmission
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpDecline
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.cut.ModelCutSeparator
import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.VarStatus
import com.eignex.klause.lp.engine.validFor
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction
import kotlin.math.abs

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
) : AutoCloseable {
    private val policy = SparseSourceLpPolicy(rowPolicy = SparseSourceLpRowPolicy.UNCONDITIONAL_EQUALITIES)
    private var region: Region? = null
    private var pendingQuery: Query? = null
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
    )

    private class Query(val bounds: List<LpBoundAssertion>) {
        var boundsInstalled = false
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
        var current: NumericalLinearLpResult.Optimal = initial
        var cutWork = 0L
        var totalAdded = 0
        var stalled = 0
        for (round in 0 until NUM_ROOT_CUT_ROUNDS) {
            if (cancellation() || cutWork >= NUM_ROOT_CUT_WORK_LIMIT || totalAdded >= NUM_MAX_ROOT_CUTS) break
            val owner = retained.solver
            val workingModel = owner.state.ownerWorkingModel() ?: break
            val exactModel = owner.state.model
            val cuts = ModelCutSeparator.separate(
                exactModel = exactModel,
                lpModel = workingModel,
                basis = current.basis,
                primal = current.point,
                numericalMode = true,
                globalBoundsOnly = true,
                maxCuts = NUM_MAX_CUTS_PER_ROUND,
                workLimit = (NUM_ROOT_CUT_WORK_LIMIT - cutWork).coerceAtMost(NUM_ROOT_ROUND_WORK_LIMIT),
                stop = cancellation,
                onWork = { w ->
                    cutWork += w
                    budget.observe(floatWork = w)
                },
            )
            if (cuts.isEmpty()) break
            val scopedRows = ArrayList<LpScopedRow>(cuts.size)
            for (cut in cuts) {
                scopedRows.add(cut.toScopedRow(nextCutRowId++))
            }
            val next = budget.resumeSparse(retained.admission, cancellation) { _, active ->
                currentStop = active
                val appended = owner.append(emptyList(), scopedRows, scoped = false, token = active)
                if (!appended || active()) return@resumeSparse null
                totalAdded += scopedRows.size
                rootCutsAdded += scopedRows.size
                rootCutRounds++
                val available = budget.funding?.availableWork ?: policy.floating.work
                if (available <= 0L) return@resumeSparse NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
                val allowance = policy.floating.copy(work = minOf(available, policy.floating.work))
                val warm = adaptBasis(owner, current.basis)
                val solved = if (warm != null) {
                    owner.solveRefinementFloat(warm, active, allowance)
                } else {
                    owner.solveFloat(warm = null, token = active, allowance = allowance)
                }
                budget.observe(floatWork = owner.lastMetrics.workOps)
                when (val term = owner.lastFloatTermination) {
                    LpFloatTermination.INFEASIBLE_CANDIDATE -> NumericalLinearLpResult.Infeasible
                    LpFloatTermination.OPTIMAL_CANDIDATE -> solved?.second
                        ?.takeIf { it.optimal && it.objective.isFinite() }
                        ?.let {
                            NumericalLinearLpResult.Optimal(
                                it.objective, it.primal, it.duals, it.basis, owner.lastMetrics.pivots,
                            )
                        }
                    else -> NumericalLinearLpResult.Stopped(term)
                }
            } ?: break
            when (next) {
                is NumericalLinearLpResult.Infeasible -> return next
                is NumericalLinearLpResult.Optimal -> {
                    val prev = current.bound
                    val gain = next.bound - prev
                    current = next
                    if (gain <= 1e-5 * maxOf(1.0, abs(prev))) {
                        stalled++
                        if (stalled >= 2) break
                    } else {
                        stalled = 0
                    }
                }
                else -> break
            }
        }
        return current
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
        return budget.resumeSparse(retained.admission, cancellation) { _, active ->
            currentStop = active
            val owner = retained.solver
            val savedDepth = owner.state.depth
            val down =
                probeSide(owner, column, upper = true, floorValue, parentBasis, iterationLimit, savedDepth, active)
                    ?: return@resumeSparse null
            if (active()) return@resumeSparse null
            val up = probeSide(
                owner,
                column,
                upper = false,
                floorValue + 1L,
                parentBasis,
                iterationLimit,
                savedDepth,
                active,
            ) ?: return@resumeSparse null
            BnbProbeResult(down, up)
        }
    }

    private fun probeSide(
        owner: LpScopedSolver,
        column: Int,
        upper: Boolean,
        endpoint: Long,
        parentBasis: Basis?,
        iterationLimit: Int,
        savedDepth: Int,
        active: ExecutionControl,
    ): BnbProbeSide? {
        if (!owner.push(active)) return null
        return try {
            val ok = owner.assertBound(
                column = column,
                upper = upper,
                side = ExactLpSide(ExactLpNumber.of(endpoint)),
                witness = nextCutRowId++,
                token = active,
            )
            if (!ok) return null
            if (owner.state.conflict != null) {
                return BnbProbeSide(objective = null, infeasible = true, iterations = 0)
            }
            val warm = adaptBasis(owner, parentBasis)
            val available = budget.funding?.availableWork ?: policy.floating.work
            if (budget.funding != null && available <= 0L) return null
            val allowance = LpFloatAllowance(work = minOf(available, policy.floating.work), iterations = iterationLimit)
            val attempt = if (warm != null) {
                owner.solveRefinementFloat(warm, active, allowance)
            } else {
                owner.solveFloat(warm = null, token = active, allowance = allowance)
            }
            budget.observe(floatWork = owner.lastMetrics.workOps)
            val iters = owner.lastMetrics.pivots
            when (owner.lastFloatTermination) {
                LpFloatTermination.INFEASIBLE_CANDIDATE -> BnbProbeSide(null, infeasible = true, iterations = iters)
                LpFloatTermination.OPTIMAL_CANDIDATE, LpFloatTermination.PIVOTS, LpFloatTermination.WORK -> {
                    val obj = attempt?.second?.objective?.takeIf { it.isFinite() }
                    BnbProbeSide(obj, infeasible = false, iterations = iters)
                }
                else -> BnbProbeSide(null, infeasible = false, iterations = iters)
            }
        } finally {
            owner.pop(savedDepth, ExecutionControl.Never)
        }
    }

    private fun adaptBasis(owner: LpScopedSolver, warm: Basis?): Basis? {
        if (warm == null) return null
        val model = owner.state.model
        if (warm.validFor(model)) return warm
        val prevRows = warm.basicVars.size
        val prevVars = warm.status.size
        val prevN = prevVars - prevRows
        if (prevN == model.n && prevRows < model.m) {
            val headings = IntArray(model.m) { i ->
                if (i < prevRows) warm.basicVars[i] else model.n + i
            }
            val statuses = Array(model.numVars) { j ->
                if (j < prevVars) warm.status[j] else VarStatus.BASIC
            }
            val extended = Basis(headings, statuses, captureEligible = false)
            if (extended.validFor(model)) return extended
        }
        return null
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
            retained = prepare(rows, costs, margin = false, cancellation) ?: return if (quantum != null &&
                preparationNeedsWork && largerAdmissionPossible && !cancellation()
            ) NumericalLinearLpResult.Paused else declinedPreparation()
            region = retained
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
        return Region(rows, receipt, LpScopedSolver(LpExactState(receipt.prepared.model), stop,
            context = budget.context, iterationLimit = policy.floating.iterations, workLimit = policy.floating.work))
    }

    private fun declinedPreparation() = NumericalLinearLpResult.Stopped(
        LpFloatTermination.WORK.takeIf { callerPreparationDeclined },
    )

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
                    return@resumeSparse if (canPause && largerBoundsOfferPossible && !active()) {
                        NumericalLinearLpResult.Paused
                    } else NumericalLinearLpResult.Stopped(null)
                }
                query.boundsInstalled = true
                val prepared = owner.metrics.preparationWork - preparation.preparationWork
                val available = funding?.availableWork?.minus(prepared)?.coerceAtLeast(0L) ?: policy.floating.work
                if (available == 0L) return@resumeSparse if (canPause && !active()) NumericalLinearLpResult.Paused
                else NumericalLinearLpResult.Stopped(LpFloatTermination.WORK)
                val allowance = if (quantum == null) {
                    policy.floating.copy(work = minOf(available, policy.floating.work))
                } else policy.floating
                val effectiveWarm = if (quantum == null) adaptBasis(owner, warm) else null
                val solved = if (quantum == null) {
                    if (effectiveWarm != null) {
                        owner.solveRefinementFloat(effectiveWarm, active, allowance)
                    } else {
                        owner.solveFloat(warm = null, token = active, allowance = allowance)
                    }
                } else owner.advanceFloat(minOf(quantum, available), allowance, token = active)
                floatWork = owner.lastMetrics.workOps
                if (owner.floatPaused) return@resumeSparse NumericalLinearLpResult.Paused
                val termination = owner.lastFloatTermination
                val pivots = owner.lastMetrics.pivots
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

    private fun prepareBounds(owner: LpScopedSolver, bounds: List<LpBoundAssertion>, token: ExecutionControl): Boolean =
        owner.pop(0, token) && owner.push(token) &&
            owner.assertBounds(bounds, token) is LpBoundBatchResult.Applied && owner.prepare(token)

    private fun retire(region: Region) {
        region.admission.close()
        budget.closeOwner(region.solver)
    }

    override fun close() {
        region?.let(::retire)
        region = null
        pendingQuery = null
    }

    private companion object {
        private const val NUM_ROOT_CUT_ROUNDS = 6
        private const val NUM_MAX_CUTS_PER_ROUND = 24
        private const val NUM_MAX_ROOT_CUTS = 128
        private const val NUM_ROOT_CUT_WORK_LIMIT = 2_000_000L
        private const val NUM_ROOT_ROUND_WORK_LIMIT = 400_000L
    }
}
