package com.eignex.klause.lp.optimization

import com.eignex.klause.bnb.BnbProbeResult
import com.eignex.klause.bnb.BnbProbeSide
import com.eignex.klause.lp.SourceLpBudget
import com.eignex.klause.lp.SourceLpSparseAdmission
import com.eignex.klause.lp.SparseSourceLp
import com.eignex.klause.lp.SparseSourceLpDecline
import com.eignex.klause.lp.SparseSourceLpPolicy
import com.eignex.klause.lp.SparseSourceLpRowPolicy
import com.eignex.klause.lp.engine.ExactLpBounds
import com.eignex.klause.lp.engine.ExactLpColumn
import com.eignex.klause.lp.engine.ExactLpModel
import com.eignex.klause.lp.engine.ExactLpNumber
import com.eignex.klause.lp.engine.ExactLpObjective
import com.eignex.klause.lp.engine.ExactLpSide
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpCertificationGrant
import com.eignex.klause.lp.engine.LpCertificationObserver
import com.eignex.klause.lp.engine.LpDirectionalBounds
import com.eignex.klause.lp.engine.LpExactState
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpProbeMetrics
import com.eignex.klause.lp.engine.LpProbeSource
import com.eignex.klause.lp.engine.LpRootGuidance
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.advanceRootGuidance
import com.eignex.klause.simplex.exact.ExactRationalInequality
import com.eignex.klause.solver.evidence.SourceScope
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

internal class LinearAuthoritySession(
    private val budget: SourceLpBudget,
    private val onLifecycle: (String, Long) -> Unit = { _, _ -> },
) : AutoCloseable {
    private data class Query(val scope: SourceScope, val columns: List<ExactLpColumn>, val inactive: Set<Int>)
    private var rows: List<ExactRationalInequality> = emptyList()
    private var owner: LpScopedSolver? = null
    private var objective: ExactLpObjective? = null
    private var sides: List<ExactLpColumn>? = null
    private var inactive: Set<Int> = emptySet()
    private var authority: SourceScope? = null
    private var effort: LpFloatAllowance? = null
    private var sparse: SparseSourceLp? = null
    private var rowPolicy: SparseSourceLpRowPolicy? = null
    private var admission: SourceLpSparseAdmission? = null
    private var query: Query? = null
    private var completed: LpRootGuidance? = null
    private var completedPolicy: SparseSourceLpPolicy? = null
    private var lifetime: LpFloatAllowance? = null
    private var appendPending = false
    private var currentToken: ExecutionControl = ExecutionControl.Never
    private val token = object : ExecutionControl() {
        override fun isCancelled(): Boolean = currentToken()
        override fun deadline() = currentToken.deadline()
        override val accounting get() = currentToken.accounting
        override val admission get() = admissionFrom(currentToken)
    }
    var preparations: Long = 0L
        private set
    var reuses: Long = 0L
        private set
    var callerAllocationDeclined = false
        private set

    fun bind(
        packed: LinearAuthorityModel,
        costs: ExactLpObjective,
        cancellation: ExecutionControl,
        build: () -> ExactLpModel?,
        authority: SourceScope? = null,
        allowance: LpFloatAllowance? = null,
        appendRows: Boolean = false,
    ): LpScopedSolver? {
        callerAllocationDeclined = false
        currentToken = cancellation
        var current = owner
        val profile = allowance ?: effort ?: LpFloatAllowance(2_000_000L, 1024)
        val changedObjective = objective?.let { !sameObjective(it, costs) } == true
        if (current == null || appendPending || current.state.model.n != packed.columns.size ||
            !sameRows(rows, packed.rows) || (changedObjective && sparse != null)) {
            val model = build() ?: return null
            val extended = current != null && appendRows && this.authority == authority && authority != null &&
                LinearAuthorityRowAppend(budget, cancellation, onLifecycle).append(current, model)
            if (extended) {
                reuses++
                onLifecycle("OwnerExtended", 1L)
                sides = null
            } else {
                if (appendRows && !cancellation() && budget.funding?.paused == true) return null
                if (current != null) {
                    if (appendRows) retireOwner() else close()
                }
                if (cancellation() || budget.paused) return null
                currentToken = cancellation
                current = LpScopedSolver(LpExactState(model), token, context = budget.context,
                    iterationLimit = profile.iterations, workLimit = profile.work)
                owner = current
                preparations++
                onLifecycle("OwnerPrepared", 1L)
            }
            rows = packed.rows
            objective = costs
            effort = profile
            appendPending = false
        } else {
            reuses++
            onLifecycle("OwnerReused", 1L)
            if (changedObjective) {
                if (!current.replaceObjective(costs, token)) return null
                objective = costs
            }
        }
        val bound = checkNotNull(current)
        effort = profile
        if (budget.paused) return null
        if (sides != packed.columns || inactive != packed.inactiveRows || this.authority != authority) {
            var mappingWork = 0L
            var mappingAllocation = 0L
            val suspended = if (sparse == null) packed.inactiveRows else checkNotNull(sparse)
                .emittedInactiveRows(packed.inactiveRows, token) { work, allocation ->
                    mappingWork += work
                    budget.observe(preparation = work)
                    if (allocation > 0L && budget.funding?.reserveAllocation(allocation) == false) {
                        callerAllocationDeclined = true
                        false
                    } else {
                        mappingAllocation += allocation
                        budget.funding?.exhausted != true
                    }
                }
            onLifecycle("InactiveRowMappingWork", mappingWork)
            onLifecycle("InactiveRowMappingAllocation", mappingAllocation)
            if (suspended == null) {
                close()
                return null
            }
            // Replace all extracted sides in one retractable scope. Sibling queries can keep the
            // matrix and factors without retaining premises from the previous source restriction.
            if (!bound.pop(0, token) || !bound.push(token)) return null
            if (!bound.suspend(suspended.mapTo(HashSet()) { it.toLong() }, token)) return null
            val assertions = ArrayList<LpBoundAssertion>()
            for ((id, column) in packed.columns.withIndex()) {
                if (token()) return null
                for ((upper, side) in listOf(false to column.bounds.lower, true to column.bounds.upper)) {
                    if (side != null) assertions += LpBoundAssertion(id, upper, side,
                        assertions.size.toLong(), bound.state.depth)
                }
            }
            val batch = bound.assertBounds(assertions, token)
            if (batch is LpBoundBatchResult.Declined) {
                close()
                return null
            }
            for (index in batch.count until assertions.size) {
                val side = assertions[index]
                if (!bound.assertBound(side.column, side.upper, side.side, side.witness, token)) return null
            }
            sides = packed.columns
            inactive = packed.inactiveRows
            this.authority = authority
        }
        return bound
    }

    fun <T> advance(
        packed: LinearAuthorityModel,
        costs: List<BigFraction>,
        constant: BigFraction,
        scope: SourceScope,
        cancellation: ExecutionControl,
        policy: SparseSourceLpPolicy,
        observer: LpCertificationObserver,
        checkedLower: BigFraction? = null,
        consume: (LpRootGuidance, SparseSourceLp, ExecutionControl) -> T?,
    ): T? {
        callerAllocationDeclined = false
        if (cancellation()) {
            close()
            return null
        }
        val zero = ExactLpNumber.of(0L)
        val objective = ExactLpObjective(costs.map(ExactLpNumber::of) +
            List(sparse?.emittedRowCount ?: packed.rows.size) { zero },
            ExactLpNumber.of(constant))
        val compatible = sparse?.model?.n == packed.columns.size &&
            rowPolicy == policy.rowPolicy &&
            this.objective?.let { sameObjective(it, objective) } == true &&
            sameRows(rows, packed.rows)
        val query = Query(scope, packed.columns, packed.inactiveRows)
        var appendRows = appendPending
        if (!compatible) {
            appendRows = packed.rows.size > rows.size && packed.rows.size - rows.size <= 64 &&
                owner != null && authority == scope && rowPolicy == policy.rowPolicy &&
                owner?.floatPaused == false
            if (appendRows) {
                admission?.close()
                admission = null
                completed = null
                completedPolicy = null
                lifetime = null
            } else close()
            admission = budget.admitSparse(cancellation) { active ->
                SparseSourceLp.prepare(packed.rows, packed.columns.map { it.copy(bounds = ExactLpBounds()) },
                    costs, constant, policy, active, funding = budget.funding).also {
                    callerAllocationDeclined = it.decline == SparseSourceLpDecline.CALLER_ALLOCATION
                }
            } ?: run {
                close()
                return null
            }
            sparse = checkNotNull(admission).prepared
            rowPolicy = policy.rowPolicy
            rows = packed.rows
            this.objective = objective.takeIf { it.size == checkNotNull(sparse).model.numVars }
                ?: ExactLpObjective(costs.map(ExactLpNumber::of) +
                    List(checkNotNull(sparse).emittedRowCount) { zero }, ExactLpNumber.of(constant))
            appendPending = appendRows
        } else if (admission == null || this.query != query) {
            admission?.close()
            admission = budget.admitSparse(checkNotNull(sparse), cancellation) ?: return null
            completed = null
            lifetime = null
        }
        this.query = query
        val reservation = admission ?: return null
        return budget.resumeSparse(reservation, cancellation) { prepared, active ->
            currentToken = active
            val funding = budget.funding
            if (funding?.paused == true) return@resumeSparse null
            val profile = if (funding == null) policy.floating else lifetime ?: policy.funded(funding.remainingWork)
                .also { lifetime = it }
            val emittedObjective = objective.takeIf { it.size == prepared.model.numVars } ?: ExactLpObjective(
                costs.map(ExactLpNumber::of) + List(prepared.emittedRowCount) { zero }, ExactLpNumber.of(constant))
            val current = bind(packed, emittedObjective, active, { prepared.model }, scope, profile, appendRows)
                ?: return@resumeSparse null
            completed?.let {
                val usable = it.primal != null || it.bound != null || it.conflict != null
                if ((it.recognizedBound == null || it.recognizedBound == checkedLower) &&
                    completedPolicy?.certificate == policy.certificate &&
                    (usable || completedPolicy?.floating == profile)) {
                    onLifecycle("QueryReused", 1L)
                    return@resumeSparse consume(it, prepared, token)
                }
                completed = null
            }
            val quantum = minOf(policy.quantum, funding?.availableWork ?: policy.quantum)
            if (quantum <= 0L) return@resumeSparse null
            val preparation = current.metrics.preparationWork
            try {
                val guidance = current.advanceRootGuidance(quantum, profile,
                    policy.certificate ?: budget.context.reconstructionLimits, token, observer,
                    checkedLower = checkedLower,
                    certificateFunding = funding?.let { activeFunding ->
                        { LpCertificationGrant(activeFunding.availableWork, activeFunding.remainingAllocation) }
                    })
                    .also {
                        val work = it.certificateMetrics?.work ?: 0L
                        if (it.termination == LpFloatTermination.INFEASIBLE_CANDIDATE) {
                            budget.observe(conflictCertification = work)
                        } else {
                            budget.observe(boundCertification = work)
                        }
                        if (!it.paused) {
                            completed = it
                            completedPolicy = policy.copy(floating = profile)
                        }
                    }
                consume(guidance, prepared, token)
            } finally {
                observer.observeSolve(current.lastMetrics, component = false)
                budget.observe(preparation = current.metrics.preparationWork - preparation,
                    floatWork = current.lastMetrics.workOps)
            }
        }.also {
            if (cancellation()) close()
        }
    }

    fun invalidateGuidance() {
        onLifecycle("GuidanceInvalidated", 1L)
        if (owner?.floatPaused == true) {
            close()
        } else {
            admission?.close()
            admission = null
            query = null
            completed = null
            lifetime = null
        }
    }

    fun <T> withGuidance(cancellation: ExecutionControl, block: (ExecutionControl) -> T?): T? {
        val reservation = admission ?: return null
        return budget.resumeSparse(reservation, cancellation) { _, active -> block(active) }
    }

    /**
     * Warm-started float strong-branching probe of `x(column) <= split` and `x(column) >= split + 1`
     * capped at [iterationLimit] iterations per side, with zero exact certification.
     */
    fun probeFloatDirectional(
        scope: SourceScope,
        column: Int,
        split: Long,
        iterationLimit: Int,
        cancellation: ExecutionControl,
    ): BnbProbeResult? {
        if (iterationLimit <= 0 || cancellation()) return null
        val current = owner?.takeIf { authority == scope && query?.scope == scope } ?: return null
        val basis = completed?.probeBasis ?: return null
        val reservation = admission ?: return null
        return budget.resumeSparse(reservation, cancellation) { _, active ->
            currentToken = active
            val savedDepth = current.state.depth
            fun probeSide(upper: Boolean, endpoint: Long): BnbProbeSide? {
                if (!current.push(active)) return null
                return try {
                    val ok = current.assertBound(
                        column = column,
                        upper = upper,
                        side = ExactLpSide(ExactLpNumber.of(endpoint)),
                        witness = 0L,
                        token = active,
                    )
                    if (!ok) return null
                    if (current.state.conflict != null) {
                        return BnbProbeSide(objective = null, infeasible = true, iterations = 0)
                    }
                    val available = budget.funding?.availableWork ?: 0L
                    if (budget.funding != null && available <= 0L) return null
                    val allowance = com.eignex.klause.lp.engine.LpFloatAllowance(
                        work = available,
                        iterations = iterationLimit,
                    )
                    val attempt = current.solveRefinementFloat(basis, active, allowance)
                    budget.observe(floatWork = current.lastMetrics.workOps)
                    val iters = current.lastMetrics.pivots
                    when (current.lastFloatTermination) {
                        LpFloatTermination.INFEASIBLE_CANDIDATE ->
                            BnbProbeSide(objective = null, infeasible = true, iterations = iters)
                        LpFloatTermination.OPTIMAL_CANDIDATE,
                        LpFloatTermination.PIVOTS,
                        LpFloatTermination.WORK,
                        -> BnbProbeSide(attempt?.second?.objective?.takeIf { it.isFinite() }, false, iters)
                        else -> BnbProbeSide(null, false, iters)
                    }
                } finally {
                    current.pop(savedDepth, ExecutionControl.Never)
                }
            }
            val down = probeSide(upper = true, split) ?: return@resumeSparse null
            if (active()) return@resumeSparse null
            val up = probeSide(upper = false, split + 1L) ?: return@resumeSparse null
            BnbProbeResult(down, up)
        }
    }

    fun <T> withDirectionalBounds(
        scope: SourceScope, column: Int, split: Long, grant: LpCertificationGrant, cancellation: ExecutionControl,
        minimumGain: Double?, observe: (LpProbeMetrics) -> Unit,
        consume: (LpDirectionalBounds, SparseSourceLp, ExecutionControl) -> T?,
    ): T? {
        val current = owner?.takeIf { authority == scope && query?.scope == scope } ?: return null
        val basis = completed?.probeBasis ?: return null
        val policy = completedPolicy ?: return null
        val reservation = admission ?: return null
        val funding = budget.funding ?: return null
        if (cancellation() || grant.work <= 1024L) return null
        return budget.resumeSparse(reservation, cancellation) { prepared, active ->
            currentToken = active
            val work = minOf(grant.work - 1024L, funding.availableWork)
            if (work <= 0L) return@resumeSparse null
            val model = current.state.ownerWorkingModel() ?: return@resumeSparse null
            val limits = grant.restrict(
                policy.certificate ?: budget.context.reconstructionLimits(model, grant.work, grant.allocation)
                    .copy(maxAttempts = 1),
            )
            val pair = current.directionalBounds(LpProbeSource(model, basis), column, split, work,
                minimumGain, limits, token, observe) ?: return@resumeSparse null
            consume(pair, prepared, token)
        }
    }

    private fun retireOwner() {
        val current = owner
        owner = null
        sides = null
        inactive = emptySet()
        authority = null
        effort = null
        appendPending = false
        if (current != null) onLifecycle("OwnerClosed", 1L)
        budget.closeOwner(current)
    }

    override fun close() {
        retireOwner()
        rows = emptyList()
        objective = null
        sides = null
        inactive = emptySet()
        authority = null
        effort = null
        sparse = null
        rowPolicy = null
        admission?.close()
        admission = null
        query = null
        completed = null
        completedPolicy = null
        lifetime = null
    }
}

private fun sameObjective(left: ExactLpObjective, right: ExactLpObjective): Boolean =
    left.size == right.size && left.constant == right.constant &&
        (0 until left.size).all { left.cost(it) == right.cost(it) }

private fun sameRows(left: List<ExactRationalInequality>, right: List<ExactRationalInequality>): Boolean =
    left.size == right.size && left.indices.all { id ->
        val a = left[id]
        val b = right[id]
        a.columns.contentEquals(b.columns) && a.coefficients == b.coefficients && a.rhs == b.rhs && a.strict == b.strict
    }
