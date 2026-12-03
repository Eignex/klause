package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisOperationWork
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd

@Suppress("TooGenericExceptionCaught") // Ownership boundaries preserve arbitrary primary and cleanup failures.
internal class LpScopedSolver(
    initial: LpExactState,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val context: LpSolveContext = LpSolveContext.Production,
    private val refactorUpdateLimit: Int = DEFAULT_REFACTOR_UPDATE_LIMIT,
    private var iterationLimit: Int = 0,
    private var workLimit: Long = 0L,
    private val trackDegeneracy: Boolean = false,
    private val maxRetainedRows: Int = Int.MAX_VALUE,
    private val pricing: LpPricingOptions = LpPricingOptions(),
    private val componentSplit: Boolean = false,
    private var preparationAllocationLimit: Long = Long.MAX_VALUE,
) : AutoCloseable {
    private val queryOwner = context.onQuery?.let { Any() }
    private var querySequence = 0L
    private val continuationCache = LpExactContinuationCache()
    private val checkedResults = LpCounterResults()
    internal val refinementCache = LpRefinementCache()
    internal val pointRecoveryCache = LpRefinementCache()
    private var trail = LpBoundTrail(initial)
    private var solver: RetainedLpSolver? = null
    private class PendingFloat(val cursor: LpSolveCursor<FloatLpResult?>, var allowance: LpFloatAllowance) {
        var reported = LpSolveMetrics()
    }
    private var pendingFloat: PendingFloat? = null
    private var floatInvocation: ExecutionControl = ExecutionControl.Never
    private val floatInvocationToken = object : ExecutionControl() {
        override fun isCancelled(): Boolean = floatInvocation()
        override fun deadline() = floatInvocation.deadline()
        override val accounting get() = floatInvocation.accounting
        override val admission get() = admissionFrom(floatInvocation)
        override val workScheduled: Boolean get() = floatInvocation.workScheduled()
    }
    val floatPaused: Boolean get() = pendingFloat != null
    val pausedTrialProgress: Map<String, Long>
        get() {
            requireAvailable()
            if (closed || pendingFloat == null) return emptyMap()
            return solver?.trialProgress.orEmpty()
        }
    val floatFundingStopped: Boolean get() = floatPaused &&
        (lastFloatTermination == LpFloatTermination.WORK || lastFloatTermination == LpFloatTermination.PIVOTS)
    private var closed = false
    private var workingActive = false
    var lastWorkingMetrics: LpWorkingMetrics? = null
        private set
    private var editAttempts = 0L
    private var editSuccesses = 0L
    private var preparationAttempts = 0L
    private var preparationSuccesses = 0L
    private var preparationWork = 0L
    private var preparationWorkLimit = Long.MAX_VALUE
    private var preparationAllocation = 0L
    private var preparationRefactorizations = 0L
    private var createdOwners = 0L
    private var closedOwners = 0L
    private var peakOwners = 0L
    private var appendBasisWork = 0L
    private var appendUnknownWork = 0L
    private var reservedConstructionWork = 0L
    private var constructionWork = 0L
    private var pendingAppendSolveWork: Long? = null
    private var pendingAppendSolveWorkComplete = false
    private var pendingAppendSolve = false
    private var pendingAppendSolveOwner: RetainedLpSolver? = null

    val state: LpExactState get() = trail.state
    internal val proofPolicy: LpCertificationPolicy get() = context.certificationPolicy
    internal val cancellationToken: ExecutionControl get() = cancellation
    internal val checkedResultStorageDeclined: Boolean get() = checkedResults.storageDeclined
    var lastResult: CertifiedLpResult? = null
        private set
    var lastMetrics: LpSolveMetrics = LpSolveMetrics()
        private set
    var lastFloatTermination: LpFloatTermination? = null
        private set
    val metrics: LpScopedMetrics get() = LpScopedMetrics(
        editAttempts, editSuccesses, preparationAttempts, preparationSuccesses,
        preparationWork, preparationRefactorizations, createdOwners, closedOwners, peakOwners,
        state.rows.size, state.rows.activeCount,
        appendBasisWork, appendUnknownWork, reservedConstructionWork, constructionWork, preparationAllocation,
    )

    val primalGuidanceState: String
        get() {
            if (closed) return "CLOSED"
            val current = solver ?: return "UNPREPARED"
            if (current !is ComponentLpSolverCapability) return "MONOLITHIC"
            if (pendingFloat != null) return "PAUSED"
            if (current.solvedExactState !== state) return "UNMATCHED_STATE"
            val metrics = current.lastMetrics
            val children = metrics.componentSolves.toLong() + metrics.componentReuses.toLong()
            val attempted = when {
                children <= 0L -> "NO_CHILD"
                children == 1L -> "ONE_CHILD"
                else -> "MULTIPLE_CHILDREN"
            }
            return "${current.lastTermination?.name ?: "NO_STOP"}_$attempted"
        }

    init {
        require(maxRetainedRows >= 0 && refactorUpdateLimit > 0 && iterationLimit >= 0 && workLimit >= 0L)
    }

    fun prepare(token: ExecutionControl = cancellation): Boolean = prepare(token, null)

    fun prepare(token: ExecutionControl, workAllowance: Long?): Boolean {
        requireAvailable()
        if (closed || token() || state.model.m > maxRetainedRows) return false
        if (solver != null) return true
        if (workAllowance != null && workAllowance <= 0L) return false
        val available = when {
            workAllowance == null -> workLimit
            workLimit <= 0L -> workAllowance
            else -> minOf(workLimit, workAllowance)
        }
        solver = prepared(state, token, workBudget = available)?.first ?: return false
        return true
    }

    fun pausedDualProposal(token: ExecutionControl): DoubleArray? {
        requireAvailable()
        val pending = pendingFloat ?: return null
        if (closed || pending.cursor.isAdvancing || token()) return null
        return solver?.pausedDualProposal(token)
    }

    fun partialPrimalGuidance(token: ExecutionControl): LpPrimalGuidance? {
        requireAvailable()
        if (closed || token()) return null
        return (solver as? ComponentLpSolverCapability)?.partialPrimalGuidance(token)
    }

    fun push(token: ExecutionControl = cancellation): Boolean = edit(token) { it.push(token) }

    fun pushToDepth(targetDepth: Int, token: ExecutionControl, onPush: () -> Unit): Boolean {
        val depth = state.depth
        if (targetDepth <= depth) return targetDepth == depth
        val added = targetDepth - depth
        if (added == 1 || preparationRestricted) {
            while (state.depth < targetDepth) {
                onPush()
                if (!push(token)) return false
            }
            return true
        }
        // Empty scopes all retain the same assertion prefix and numerical model.
        onPush()
        var additionalAttempts = 0L
        return try {
            val advanced = edit(token) { trail ->
                trail.pushToDepth(targetDepth, token) {
                    onPush()
                    additionalAttempts++
                }
            }
            if (advanced) editSuccesses += additionalAttempts
            advanced
        } finally {
            editAttempts += additionalAttempts
        }
    }

    fun assertBound(
        column: Int,
        upper: Boolean,
        side: ExactLpSide,
        witness: Long,
        token: ExecutionControl = cancellation,
    ): Boolean = edit(token) { it.assertBound(column, upper, side, witness, token) }

    @Suppress("TooGenericExceptionCaught") // Numerical refresh can retire factors before a cleanup failure.
    fun assertBounds(assertions: List<LpBoundAssertion>, token: ExecutionControl = cancellation): LpBoundBatchResult {
        requireAvailable()
        if (closed || token()) return LpBoundBatchResult.Declined(0)
        val next = LpBoundTrail(state)
        val result = next.assertBounds(assertions, token)
        editAttempts += result.count
        if (result is LpBoundBatchResult.Declined || next.state === state) return result
        discardFloatProgress()
        try {
            if (!adoptNumerical(next.state, token)) return LpBoundBatchResult.Declined(result.count)
        } catch (primary: Throwable) {
            try {
                close()
            } catch (cleanup: Throwable) {
                primary.addSuppressed(cleanup)
            }
            throw primary
        }
        publish(next)
        editSuccesses += result.count - 1L
        return result
    }

    fun pop(targetDepth: Int, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.pop(targetDepth, token) }

    fun resetRoot(token: ExecutionControl = cancellation): Boolean = edit(token) { it.resetRoot(token) }

    fun resetRoot(initial: LpExactState, token: ExecutionControl = cancellation): Boolean {
        requireAvailable()
        if (initial.depth != 0) return false
        return adopt(initial, token)
    }

    fun adopt(initial: LpExactState, token: ExecutionControl = cancellation): Boolean {
        requireAvailable()
        editAttempts++
        if (closed || token() || !state.sameMatrix(initial)) return false
        if (initial === state && pendingFloat != null) {
            editSuccesses++
            return true
        }
        if (initial !== state) discardFloatProgress()
        if (!adoptNumerical(initial, token)) return false
        publish(LpBoundTrail(initial))
        return true
    }

    fun replaceObjective(objective: ExactLpObjective, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.replaceObjective(objective, token) }

    fun recenter(origins: List<ExactLpNumber>, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.recenter(origins, token) }

    fun append(row: LpScopedRow, scoped: Boolean, token: ExecutionControl = cancellation): Boolean = edit(token, true) {
        state.model.m < maxRetainedRows && it.append(row, scoped, token)
    }

    fun append(
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = cancellation,
        permanentRows: Set<Long> = emptySet(),
    ): Boolean = edit(token, true) {
        rows.size <= maxRetainedRows - state.model.m && it.append(columns, rows, scoped, token, permanentRows)
    }

    fun deactivate(id: Long, token: ExecutionControl = cancellation): Boolean = edit(token) { it.deactivate(id, token) }

    fun suspend(ids: Set<Long>, token: ExecutionControl = cancellation): Boolean =
        edit(token) { it.suspend(ids, token) }

    fun replaceRows(
        retired: Set<Long>,
        columns: List<LpStructuralColumn>,
        rows: List<LpScopedRow>,
        scoped: Boolean,
        token: ExecutionControl = cancellation,
        permanentRows: Set<Long> = emptySet(),
        objective: ExactLpObjective? = null,
        assertions: List<LpBoundAssertion> = emptyList(),
    ): Boolean = edit(token, rows.isNotEmpty() || columns.isNotEmpty()) {
        if (rows.size > maxRetainedRows - state.model.m) return@edit false
        it.replaceRows(retired, columns, rows, scoped, token, permanentRows, objective, assertions)
    }

    fun compact(token: ExecutionControl = cancellation): Boolean = compact(LpLayoutRemap(state.model.n,
        state.rows), token)

    fun compact(remap: LpLayoutRemap, token: ExecutionControl = cancellation): Boolean =
        edit(token, compaction = remap) { it.compact(remap, token) }

    val continuationLimits get() = context.continuationLimits

    val basisLifecycleWork: BasisOperationWork? get() = (solver as? PersistentLpSolver)?.basisLifecycleWork

    @Suppress("TooGenericExceptionCaught")
    fun solve(
        warm: Basis? = null,
        token: ExecutionControl = cancellation,
        counterResults: LpCounterResults? = null,
        continuationLimits: ExactContinuationLimits = this.continuationLimits,
        fullContinuation: Boolean = true,
        observer: LpCertificationObserver? = null,
        refinementLimits: LpRefinementLimits = context.refinementLimits,
        sparsePointRecovery: Boolean = false,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        projectedRootPoint: ((List<BigFraction>) -> Boolean)? = null,
        coldRootTrace: LpColdRootTrace? = null,
    ): CertifiedLpResult? {
        requireAvailable()
        if (closed || token()) {
            lastMetrics = LpSolveMetrics()
            return null
        }
        if (state.conflict != null) discardFloatProgress()
        certifyBoundConflict(state, token, context.certificationPolicy, observer, claim)?.let {
            if (token()) return null
            lastResult = it
            lastMetrics = LpSolveMetrics()
            lastFloatTermination = null
            return it
        }
        val projectionMetrics = if (projectedRootPoint != null && warm == null && solver == null &&
            state.depth == 0 && claim == LpClaim.FEASIBLE_COMPLETION && !componentSplit && context.onQuery == null &&
            workLimit == 0L && iterationLimit == 0 && !preparationRestricted &&
            context.certificationPolicy === ProductionLpCertificationPolicy
        ) {
            lastMetrics = LpSolveMetrics()
            val point = projectRootPoint(token, refinementLimits, projectedRootPoint, observer, coldRootTrace)
            if (point != null && !token()) {
                lastResult = point
                lastFloatTermination = null
                return point
            }
            lastMetrics
        } else null
        val attempt = (if (projectionMetrics == null) solveFloat(warm, token, coldRootTrace = coldRootTrace) else try {
            solveFloat(warm, token, coldRootTrace = coldRootTrace)
        } finally {
            lastMetrics = projectionMetrics + lastMetrics
        }) ?: return null
        if (coldRootTrace != null) {
            coldRootTrace.basis = attempt.second?.basis
            coldRootTrace.floatingPoint = attempt.second?.primal
        }
        val model = coldRootTrace.measure(LpColdRootStage.FULL_INPUT) { requireNotNull(state.ownerWorkingModel()) }
        val certified = coldRootTrace.measure(LpColdRootStage.EXACT) { certifyLpResult(
            model,
            attempt.first,
            attempt.second,
            token,
            policy = context.certificationPolicy,
            counterResults = counterResults ?: checkedResults,
            continuationCache = continuationCache,
            continuationLimits = continuationLimits,
            fullContinuation = fullContinuation,
            observer = observer,
            sparsePointRecovery = sparsePointRecovery,
            claim = claim,
            refinement = LpRefinementRequest(
                this,
                refinementCache,
                refinementLimits,
                workLimit,
                iterationLimit,
                preparationWork,
                lastMetrics,
                onBasisVerification = context.onRefinementBasisVerification,
            ),
            reconstructionLimits = context.reconstructionLimits,
            basisLimits = context.basisLimits,
        ) }
        if (token()) return null
        lastResult = certified
        return certified
    }

    private fun projectRootPoint(
        token: ExecutionControl,
        limits: LpRefinementLimits,
        acceptsPoint: (List<BigFraction>) -> Boolean,
        observer: LpCertificationObserver?,
        coldRootTrace: LpColdRootTrace?,
    ): CertifiedLpResult? {
        val admission = token.admission?.takeIf { it.metered }
        val limit = minOf(
            context.continuationLimits.maxWork,
            admission?.quotaAvailable?.div(2L) ?: Long.MAX_VALUE,
            Int.MAX_VALUE.toLong(),
        ).toInt()
        if (limit <= 0 || token()) return null
        val reservation = if (admission == null) null else admission.reserve(limit) ?: return null
        val budget = LpColdPointWork(token, (reservation?.capacity ?: limit).toLong(), limits.maxAllocation)
        val timer = LpPhaseTimer(observer, LpSolvePhase.ROOT_POINT_PROJECTION)
        var accepted = false
        return try {
            val projection = coldRootTrace.measure(LpColdRootStage.MODEL_PROJECTION) {
                budget.project { state.model.projectFreeLogicalRows(it) }
            } ?: return null
            val proposal = projectedFloat(projection.model, budget, coldRootTrace) ?: return null
            val basis = coldRootTrace.measure(LpColdRootStage.LIFT_BASIS) {
                budget.project { projection.lift(proposal.basis, it) }
            } ?: return null
            val full = coldRootTrace.measure(LpColdRootStage.FULL_INPUT) {
                budget.project { state.ownerWorkingModel(it) }
            } ?: return null
            val grant = budget.grant
            if (budget.stop()) return null
            val proofCache = LpRefinementCache()
            val proof = try {
                coldRootTrace.measure(LpColdRootStage.EXACT) {
                    recoverExactPointWitness(full, proposal.primal,
                        LpRefinementRequest(this, refinementCache, limits.copy(
                            maxWork = minOf(limits.maxWork, grant.work),
                            maxAllocation = minOf(limits.maxAllocation, grant.allocation),
                        )), budget.stop, pointCache = proofCache)
                }
            } finally {
                budget.record(proofCache.work, proofCache.allocation)
            }
            val witness = proof.witness?.takeIf { acceptsPoint(it.primal) } ?: return null
            if (budget.stop()) return null
            val beforeWork = preparationWork
            val beforeAllocation = preparationAllocation
            val warmOwner = try {
                coldRootTrace.measure(LpColdRootStage.FULL_WARM_PREPARATION) {
                    prepared(state, budget.stop, warm = basis, workBudget = budget.grant.work,
                        allocationBudget = budget.grant.allocation, grantForPreparationOnly = true)
                }
            } finally {
                budget.record(preparationWork - beforeWork, preparationAllocation - beforeAllocation)
            } ?: return null
            if (budget.stop()) {
                closeOwner(warmOwner.first)
                return null
            }
            solver = warmOwner.first
            if (coldRootTrace != null) {
                coldRootTrace.basis = warmOwner.second
                coldRootTrace.floatingPoint = proposal.primal
            }
            accepted = true
            CertifiedLpResult(null, null, witness, null, null, false, { null }, exactPoint = proof)
        } finally {
            if (reservation == null) token.charge(budget.work) else {
                val used = minOf(budget.work, reservation.capacity.toLong())
                reservation.settle(used.toInt())
                token.charge(budget.work - used)
            }
            timer.finish(if (accepted) "ACCEPTED" else "DECLINED", budget.work, lastMetrics.pivots)
        }
    }

    private fun projectedFloat(
        model: ExactLpModel,
        budget: LpColdPointWork,
        coldRootTrace: LpColdRootTrace?,
    ): FloatLpResult? {
        if (budget.stop()) return null
        val grant = budget.grant
        return LpScopedSolver(LpExactState(model), budget.stop, context,
            refactorUpdateLimit, iterationLimit, grant.work, trackDegeneracy, maxRetainedRows, pricing).use { child ->
            child.restrictPreparation(grant)
            val ready = try {
                coldRootTrace.measure(LpColdRootStage.NUMERICAL_PREPARATION) {
                    child.prepare(budget.stop, grant.work)
                }
            } finally {
                val spent = child.metrics
                budget.record(spent.preparationWork, spent.preparationAllocation)
                lastMetrics += LpSolveMetrics(workOps = spent.preparationWork,
                    initialRefactorizations = spent.preparationRefactorizations.toInt())
            }
            if (!ready || budget.stop()) return null
            try {
                child.solveFloat(token = budget.stop, allowance = LpFloatAllowance(budget.grant.work, iterationLimit),
                    coldRootTrace = coldRootTrace)?.second
            } finally {
                val spent = child.lastMetrics
                budget.record(saturatedAdd(spent.workOps, spent.preparationOps))
                lastMetrics += spent
            }
        }
    }

    fun directionalGains(
        pointModel: LpModel,
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalGain>? {
        val reason = when {
            token() -> LpProbeDecline.CANCELLED
            closed -> LpProbeDecline.OWNER
            workingActive || pendingFloat != null -> LpProbeDecline.BUSY
            state !== pointModel.exactState -> LpProbeDecline.STALE_POINT
            solver !is LpDirectionalProbeSolver -> LpProbeDecline.OWNER
            else -> null
        }
        if (reason != null) {
            observe(LpProbeMetrics(0L, 0L, 0, reason))
            return null
        }
        val current = solver as LpDirectionalProbeSolver
        val values = current.directionalGains(
            pointModel, columns, splits, allowance, token, observe,
        )
        if (values != null) {
            val changed = when {
                token() -> LpProbeDecline.CANCELLED
                closed || solver !== current -> LpProbeDecline.OWNER
                state !== pointModel.exactState -> LpProbeDecline.STALE_POINT
                workingActive || pendingFloat != null -> LpProbeDecline.BUSY
                else -> null
            }
            if (changed != null) {
                observe(LpProbeMetrics(0L, 0L, 0, changed))
                return null
            }
        }
        return values
    }

    fun directionalValues(
        source: LpProbeSource,
        columns: IntArray,
        splits: LongArray,
        allowance: Long,
        token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): List<LpDirectionalValues>? {
        val reason = when {
            token() -> LpProbeDecline.CANCELLED
            closed -> LpProbeDecline.OWNER
            workingActive || pendingFloat != null -> LpProbeDecline.BUSY
            state !== source.model.exactState -> LpProbeDecline.STALE_POINT
            solver !is LpDirectionalValueSolver -> LpProbeDecline.OWNER
            else -> null
        }
        if (reason != null) {
            observe(LpProbeMetrics(0L, 0L, 0, reason))
            return null
        }
        return (solver as LpDirectionalValueSolver).directionalValues(
            source, columns, splits, allowance, token, observe,
        )
    }

    fun directionalCosts(
        pointModel: LpModel,
        columns: IntArray,
        allowance: Long,
        token: ExecutionControl,
        charge: (Long) -> Unit,
    ): List<LpDirectionalCost?>? {
        if (closed || workingActive || pendingFloat != null || state !== pointModel.exactState || token()) return null
        return (solver as? LpDirectionalCostSolver)?.directionalCosts(pointModel, columns, allowance, token, charge)
    }

    fun solveFloat(
        warm: Basis? = null,
        token: ExecutionControl = cancellation,
        allowance: LpFloatAllowance? = null,
        coldRootTrace: LpColdRootTrace? = null,
    ): Pair<LpSolver, FloatLpResult?>? {
        require(warm == null || allowance == null) { "an explicit allowance requires retained factors" }
        return solveFloatQuery(warm, token, allowance, coldRootTrace)
    }

    fun solveRefinementFloat(
        warm: Basis?,
        token: ExecutionControl,
        allowance: LpFloatAllowance,
    ): Pair<LpSolver, FloatLpResult?>? = solveFloatQuery(warm, token, allowance)

    private fun solveFloatQuery(
        warm: Basis?,
        token: ExecutionControl,
        allowance: LpFloatAllowance?,
        coldRootTrace: LpColdRootTrace? = null,
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        discardFloatProgress()
        lastResult = null
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        val previous = solver
        if (!coldRootTrace.measure(LpColdRootStage.NUMERICAL_PREPARATION) { prepare(token) }) return null
        val current = requireNotNull(solver)
        var failure: Throwable? = null
        var solveStarted = false
        val result = try {
            try {
                val adopted = coldRootTrace.measure(LpColdRootStage.NUMERICAL_PREPARATION) {
                    adoptPrepared(current, state, token)
                }
                if (!adopted) return null
                solveStarted = true
                val queryAllowance = allowance ?: if (current is ComponentLpSolver) {
                    LpFloatAllowance(workLimit, iterationLimit)
                } else null
                observeFloatQuery(current, current === previous, queryAllowance, token, LpQueryRoute.SCOPED_FLOAT)
                coldRootTrace.measure(LpColdRootStage.FLOATING) {
                    when {
                        warm == null -> current.resolveBounds(queryAllowance)
                        allowance != null && current is PersistentLpSolver ->
                            current.withFloatAllowance(allowance) { current.solve(warm) }
                        else -> current.solve(warm)
                    }
                }.also {
                    lastFloatTermination = current.lastTermination
                }
            } catch (primary: Throwable) {
                failure = primary
                throw primary
            } finally {
                completeSolveCompletion(current, failure, solveStarted)
            }
        } catch (primary: Throwable) {
            lastFloatTermination = null
            throw primary
        }
        if (token()) {
            lastFloatTermination = LpFloatTermination.CANCELLED
            return null
        }
        return current to result
    }

    fun advanceFloat(
        quantum: Long,
        allowance: LpFloatAllowance,
        token: ExecutionControl = cancellation,
        retainFundingStop: Boolean = false,
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        require(quantum > 0L && allowance.work > 0L)
        floatInvocation = token
        lastResult = null
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        if (closed || token() || cancellation()) {
            discardFloatProgress()
            return null
        }
        if (retainFundingStop) {
            if (workLimit > 0L) workLimit = maxOf(workLimit, allowance.work)
            if (iterationLimit > 0) iterationLimit = maxOf(iterationLimit, allowance.iterations)
        }
        val previous = solver
        if (!prepare(token)) {
            discardFloatProgress()
            return null
        }
        val current = requireNotNull(solver)
        if (current !is ResumableLpSolver) {
            return solveFloat(token = token, allowance = allowance.copy(work = minOf(quantum, allowance.work)))
        }
        var pending = pendingFloat
        if (retainFundingStop && pending != null && pending.allowance != allowance) {
            if (!current.promoteSolve(allowance)) {
                discardFloatProgress()
                return advanceFloat(quantum, allowance, token, retainFundingStop)
            }
            pending.allowance = allowance
        }
        if (pending == null) {
            if (!adoptPrepared(current, state, floatInvocationToken)) {
                if (solver === current) {
                    solver = null
                    closeOwner(current)
                }
                return null
            }
            observeFloatQuery(current, current === previous, allowance, token,
                LpQueryRoute.SCOPED_CONTINUATION, quantum, retainFundingStop)
            pending = PendingFloat(current.openSolve(allowance, retainFundingStop), allowance)
            pendingFloat = pending
        }
        try {
            val step = pending.cursor.advance(quantum)
            val actual = current.lastMetrics
            lastMetrics = actual - pending.reported
            pending.reported = actual
            if (step is LpSolveStep.Paused) {
                lastFloatTermination = current.lastTermination
                if (token() || cancellation()) discardFloatProgress()
                return null
            }
            pendingFloat = null
            pending.cursor.close()
            lastFloatTermination = current.lastTermination
            recordPendingAppendSolve(current)
            if (token() || cancellation()) {
                lastFloatTermination = LpFloatTermination.CANCELLED
                return null
            }
            return current to (step as LpSolveStep.Completed<FloatLpResult?>).value
        } catch (primary: Throwable) {
            try {
                discardFloatProgress()
            } catch (cleanup: Throwable) {
                if (cleanup !== primary) primary.addSuppressed(cleanup)
            }
            throw primary
        }
    }

    private fun observeFloatQuery(
        current: RetainedLpSolver,
        retained: Boolean,
        allowance: LpFloatAllowance?,
        token: ExecutionControl,
        route: LpQueryRoute,
        quantum: Long? = null,
        retainFundingStop: Boolean = false,
    ) {
        val observer = context.onQuery ?: return
        val model = state.ownerWorkingModel(LpProjectionMeter(cancellation = token)) ?: return
        check(querySequence < Long.MAX_VALUE) { "LP query sequence exhausted" }
        val query = LpQueryObservation(checkNotNull(queryOwner), ++querySequence, model, retained,
            allowance?.work ?: workLimit, null, 0.0, false, null, pricing, componentSplit,
            route, allowance != null, allowance?.iterations ?: iterationLimit, quantum, retainFundingStop,
            refactorUpdateLimit, trackDegeneracy) { current.continuationBasis(model) }
        try {
            observer(query)
        } finally {
            query.release()
        }
    }

    private fun discardFloatProgress() {
        val pending = pendingFloat ?: return
        pendingFloat = null
        val current = solver
        solver = null
        var failure: Throwable? = null
        try {
            pending.cursor.close()
            if (current != null) recordPendingAppendSolve(current)
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            if (current != null) closeOwner(current, failure)
        }
    }

    private inline fun edit(
        token: ExecutionControl,
        append: Boolean = false,
        compaction: LpLayoutRemap? = null,
        change: (LpBoundTrail) -> Boolean,
    ): Boolean {
        requireAvailable()
        editAttempts++
        if (closed || token.admission?.exhausted == true || token.pollStop()) return false
        val next = LpBoundTrail(state)
        if (!change(next)) return false
        if (next.state === state) {
            editSuccesses++
            return true
        }
        discardFloatProgress()
        if (next.state.matrixRevision != state.matrixRevision) {
            return replace(next, token, append, compaction)
        }
        if (!adoptNumerical(next.state, token)) return false
        publish(next)
        return true
    }

    private fun adoptNumerical(next: LpExactState, token: ExecutionControl): Boolean {
        val current = solver ?: return !token.pollStop()
        if (next !== state && preparationRestricted) {
            val projection = LpProjectionMeter(
                workLimit = (preparationWorkLimit - preparationWork).coerceAtLeast(0L),
                allocationLimit = (preparationAllocationLimit - preparationAllocation).coerceAtLeast(0L),
                cancellation = token,
            )
            var constructionBound = 0L
            try {
                val model = next.ownerWorkingModel(projection) ?: return false
                projection.reserveVectors(next.model)
                val bound = LpScalingView.constructionWorkBound(model)
                projection.reserve(bound, 0L, matrix = true)
                constructionBound = bound
                return adoptPrepared(current, next, token)
            } catch (_: LpProjectionStop) {
                return false
            } finally {
                preparationWork = saturatedAdd(preparationWork, projection.work)
                preparationAllocation = saturatedAdd(preparationAllocation, projection.allocation)
                reservedConstructionWork = saturatedAdd(reservedConstructionWork, constructionBound)
                constructionWork = saturatedAdd(constructionWork,
                    (current as? PersistentLpSolver)?.takePendingPreparationWork() ?: 0L)
            }
        }
        if (next.canProjectWorkingModel(token)) return adoptPrepared(current, next, token)
        if (token.pollStop()) return false
        retireNumerical()
        return !token.pollStop()
    }

    private fun adoptPrepared(current: RetainedLpSolver, next: LpExactState, token: ExecutionControl): Boolean =
        try {
            current.adopt(next, token)
        } finally {
            if (current is ComponentLpSolver && current.isClosed) retireNumerical()
        }

    private fun retireNumerical() {
        val current = solver ?: return
        recordPendingAppendSolve(current)
        solver = null
        closeOwner(current)
    }

    internal fun requireAvailable() {
        check(!workingActive) { "source owner is suspended by a working scope" }
    }

    internal fun restrictPreparation(grant: LpCertificationGrant) {
        preparationWorkLimit = minOf(preparationWorkLimit, saturatedAdd(preparationWork, grant.work))
        preparationAllocationLimit = minOf(preparationAllocationLimit,
            saturatedAdd(preparationAllocation, grant.allocation))
    }

    private val preparationRestricted: Boolean
        get() = preparationAllocationLimit != Long.MAX_VALUE || preparationWorkLimit != Long.MAX_VALUE

    fun <T> withWorkingModel(
        working: LpWorkingModel,
        token: ExecutionControl = cancellation,
        allowance: LpFloatAllowance? = null,
        block: (LpWorkingScope) -> T,
    ): T {
        requireAvailable()
        check(!closed) { "scoped solver is closed" }
        discardFloatProgress()
        require(working.source === state) { "working model belongs to another source state" }
        require(allowance == null || (allowance.work > 0L && allowance.iterations > 0))
        val childWork = allowance?.work?.let { if (workLimit > 0L) minOf(it, workLimit) else it } ?: workLimit
        val childIterations = allowance?.iterations?.let {
            if (iterationLimit > 0) minOf(it, iterationLimit) else it
        } ?: iterationLimit
        // Funded corrections carry a whole-model warm basis and meter a single numerical owner.
        val childSplit = componentSplit && allowance == null
        val scopeToken = cancellation or token
        val child = LpScopedSolver(
            working.state, scopeToken, context, refactorUpdateLimit, childIterations, childWork,
            trackDegeneracy, maxRetainedRows, pricing, childSplit,
        )
        val scope = LpWorkingScope(working, child, scopeToken)
        workingActive = true
        lastResult = null
        lastWorkingMetrics = null
        var failure: Throwable? = null
        try {
            return block(scope)
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            try {
                scope.close(failure)
            } finally {
                lastWorkingMetrics = scope.metrics
                lastResult = null
                workingActive = false
            }
        }
    }

    // The caller supplies the objective-independent region; root depth alone is not provenance.
    fun replaceObjective(
        objective: ExactLpObjective,
        baseRegion: LpExactState,
        token: ExecutionControl = cancellation,
    ): Boolean {
        requireAvailable()
        if (closed || token() || baseRegion.depth != 0) return false
        val next = LpBoundTrail(baseRegion)
        if (!next.replaceObjective(objective, token)) return false
        if (state.sameMatrix(next.state)) return resetRoot(next.state, token)
        discardFloatProgress()
        editAttempts++
        val replacement = prepared(next.state, token, allowComponents = false) ?: return false
        var published = false
        var failure: Throwable? = null
        try {
            if (token()) return false
            val old = solver
            if (old != null) recordPendingAppendSolve(old)
            solver = replacement.first
            clearPendingAppendSolve()
            publish(next)
            published = true
            if (old != null) closeOwner(old)
            return true
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            if (!published) closeOwner(replacement.first, failure)
        }
    }

    private fun publish(next: LpBoundTrail) {
        trail = next
        lastResult = null
        lastMetrics = LpSolveMetrics()
        editSuccesses++
    }

    private fun replace(
        next: LpBoundTrail,
        token: ExecutionControl,
        append: Boolean,
        compaction: LpLayoutRemap? = null,
    ): Boolean {
        val preparationGrant = if (preparationWorkLimit == Long.MAX_VALUE) null
        else (preparationWorkLimit - preparationWork).coerceAtLeast(0L)
        if (preparationGrant != null && preparationGrant == 0L) return false
        if (preparationGrant == null && !next.state.canProjectWorkingModel(token)) {
            if (token()) return false
            retireNumerical()
            if (token()) return false
            publish(next)
            return true
        }
        var replacementWorkLimit = if (preparationGrant == null) workLimit
        else minOf(preparationGrant, workLimit.takeIf { it > 0L } ?: Long.MAX_VALUE)
        val components = solver as? ComponentLpSolver
        if (append && compaction == null && components != null) {
            preparationAttempts++
            val adopted = appendComponentRows(next.state, components, token, replacementWorkLimit)
            if (adopted) {
                preparationSuccesses++
                publish(next)
                return true
            }
            solver = null
            closeOwner(components)
            if (replacementWorkLimit > 0L) {
                if (components.lastMetrics.workOps >= replacementWorkLimit) return false
                replacementWorkLimit -= components.lastMetrics.workOps
            }
        }
        if (append) solver?.let { recordPendingAppendSolve(it) }
        val warm = if (append) {
            (solver as? PersistentLpSolver)?.retainedBasis()?.extended(state.model, next.state.model)
        } else null
        val expected = if (compaction != null) {
            // Seat the disappearing logicals in an isolated old-size owner before deleting their slots.
            val staging = prepared(state, token) ?: return false
            var failure: Throwable? = null
            try {
                staging.second.basicVars.map { compaction.column(it) }.filter { it >= 0 }.toIntArray()
            } catch (primary: Throwable) {
                failure = primary
                throw primary
            } finally {
                closeOwner(staging.first, failure)
            }
        } else {
            IntArray(next.state.model.m) { next.state.model.n + it }
        }
        val initialComponents = componentSplit && solver == null && components == null && compaction == null
        val replacement = prepared(next.state, token, append, warm, replacementWorkLimit,
            allowComponents = initialComponents) ?: return false
        var published = false
        var failure: Throwable? = null
        try {
            val replacementWork = if (append) appendBasisLifecycleWork(replacement.first) else null
            if (append) recordAppendWork(replacementWork)
            val pendingWork = basisWorkUnits(replacementWork)
            if ((warm == null && !replacement.second.basicVars.contentEquals(expected)) || token()) return false
            val old = solver
            if (!append && old != null) recordPendingAppendSolve(old)
            solver = replacement.first
            if (append) {
                pendingAppendSolveWork = pendingWork
                pendingAppendSolveWorkComplete = basisWorkComplete(replacementWork)
                pendingAppendSolve = true
                pendingAppendSolveOwner = replacement.first
            } else {
                clearPendingAppendSolve()
            }
            publish(next)
            published = true
            if (old != null) closeOwner(old)
            return true
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            if (!published) closeOwner(replacement.first, failure)
        }
    }

    private fun appendComponentRows(
        next: LpExactState,
        components: ComponentLpSolver,
        token: ExecutionControl,
        workBudget: Long,
    ): Boolean = try {
        components.appendLocalRows(next, token, workBudget) { part, childToken, childWork ->
            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                childWork, trackDegeneracy, context.engineFactory,
                componentPricing(part, next.model.n, components.rowOnlyRows))
        }
    } catch (primary: Throwable) {
        solver = null
        closeOwner(components, primary)
        throw primary
    } finally {
        preparationWork = saturatedAdd(preparationWork, components.lastMetrics.workOps)
        reservedConstructionWork = saturatedAdd(reservedConstructionWork, components.lastReservedConstructionWork)
        constructionWork = saturatedAdd(constructionWork, components.lastMetrics.preparationOps)
        preparationRefactorizations += components.lastRefactorizations
    }

    private fun recordAppendWork(work: Long?, complete: Boolean = work != null) {
        var aggregateComplete = true
        if (work != null) {
            appendBasisWork = saturatedAdd(appendBasisWork, work)
            aggregateComplete = appendBasisWork != Long.MAX_VALUE
        }
        if (!complete || work == null || !aggregateComplete) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
        }
    }

    private fun appendBasisLifecycleWork(owner: RetainedLpSolver) = try {
        (owner as? PersistentLpSolver)?.basisLifecycleWork
    } catch (telemetry: Throwable) {
        appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
        throw telemetry
    }

    private fun recordAppendWork(work: com.eignex.klause.simplex.basis.BasisOperationWork?) {
        recordAppendWork(basisWorkUnits(work), basisWorkComplete(work))
    }

    @Suppress("TooGenericExceptionCaught")
    private fun recordPendingAppendSolve(current: RetainedLpSolver) {
        if (!pendingAppendSolve) return
        if (current !== pendingAppendSolveOwner) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
            clearPendingAppendSolve()
            return
        }
        val before = pendingAppendSolveWork
        val beforeComplete = pendingAppendSolveWorkComplete
        try {
            val afterWork = (current as? PersistentLpSolver)?.basisLifecycleWork
            val after = basisWorkUnits(afterWork)
            val delta = if (before != null && after != null && after >= before) after - before else null
            recordAppendWork(delta, beforeComplete && basisWorkComplete(afterWork))
        } catch (failure: Throwable) {
            appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
            throw failure
        } finally {
            clearPendingAppendSolve()
        }
    }

    private fun clearPendingAppendSolve() {
        pendingAppendSolve = false
        pendingAppendSolveOwner = null
        pendingAppendSolveWork = null
        pendingAppendSolveWorkComplete = false
    }

    @Suppress("TooGenericExceptionCaught")
    private fun completeSolveCompletion(current: RetainedLpSolver, primary: Throwable?, solveStarted: Boolean) {
        try {
            recordSolveCompletion(current, primary, solveStarted)
        } catch (telemetry: Throwable) {
            if (primary == null) throw telemetry
            if (telemetry !== primary) primary.addSuppressed(telemetry)
        }
    }

    @Suppress("TooGenericExceptionCaught")
    private fun recordSolveCompletion(current: RetainedLpSolver, primary: Throwable?, solveStarted: Boolean) {
        var failure = primary
        if (solveStarted) {
            try {
                lastMetrics = current.lastMetrics
            } catch (telemetry: Throwable) {
                if (failure == null) {
                    failure = telemetry
                } else if (failure !== telemetry) {
                    failure.addSuppressed(telemetry)
                }
            }
        }
        try {
            recordPendingAppendSolve(current)
        } catch (telemetry: Throwable) {
            if (failure == null) {
                failure = telemetry
            } else if (failure !== telemetry) {
                failure.addSuppressed(telemetry)
            }
        }
        if (primary == null && failure != null) throw failure
    }

    private fun prepared(
        next: LpExactState,
        token: ExecutionControl,
        recordRejectedAppendWork: Boolean = false,
        warm: Basis? = null,
        workBudget: Long = workLimit,
        allowComponents: Boolean = componentSplit,
        allocationBudget: Long = Long.MAX_VALUE,
        grantForPreparationOnly: Boolean = false,
    ): Pair<RetainedLpSolver, Basis>? {
        preparationAttempts++
        var candidate: RetainedLpSolver? = null
        var accepted = false
        var failure: Throwable? = null
        val projection = LpProjectionMeter(
            workLimit = minOf(if (workBudget > 0L) workBudget else Long.MAX_VALUE,
                (preparationWorkLimit - preparationWork).coerceAtLeast(0L)),
            allocationLimit = minOf(allocationBudget, (preparationAllocationLimit - preparationAllocation).coerceAtLeast(0L)),
            cancellation = token,
        )
        var constructionBound = 0L
        try {
            if (token() || next.model.m > maxRetainedRows) return null
            val working = next.ownerWorkingModel(projection)?.also {
                // The numerical owner refreshes its scaled vectors while adopting this state.
                projection.reserveVectors(next.model)
                // The reserved scaling bound competes with decomposition and numerical preparation.
                val bound = LpScalingView.constructionWorkBound(it)
                projection.reserve(bound, 0L, matrix = true)
                constructionBound = bound
            } ?: return null
            if (workBudget > 0L && projection.work >= workBudget) return null
            candidate = if (allowComponents && warm == null) {
                componentLpSolverOrNull(
                    working, token, projection,
                    { part, childToken, rowOnlyRows ->
                        val remaining = if (workBudget > 0L) workBudget - projection.work else 0L
                        if (workBudget > 0L && remaining <= 0L) throw LpProjectionStop()
                        newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                            remaining, trackDegeneracy, context.engineFactory,
                            componentPricing(part, working.n, rowOnlyRows))
                    },
                    ::ComponentLpSolver,
                )
            } else null
            val remainingWork = if (workBudget > 0L) workBudget - projection.work else 0L
            if (workBudget > 0L && remainingWork <= 0L) return null
            if (candidate == null) candidate = newPersistentLpSolver(
                working,
                if (grantForPreparationOnly) cancellation else token,
                refactorUpdateLimit,
                iterationLimit,
                if (grantForPreparationOnly) workLimit else remainingWork,
                trackDegeneracy,
                context.engineFactory,
                pricing,
            )
            createdOwners++
            peakOwners = maxOf(peakOwners, createdOwners - closedOwners)
            if (!candidate.adopt(next, token)) return null
            val basis = try {
                when (val current = candidate) {
                    is PersistentLpSolver -> when {
                        warm == null -> current.prepareLogicals(token)
                        grantForPreparationOnly -> current.withFloatAllowance(LpFloatAllowance(remainingWork, iterationLimit)) {
                            current.prepareBasis(warm, token)
                        }
                        else -> current.prepareBasis(warm, token)
                    }
                    is ComponentLpSolver -> current.prepareLogicals(token, remainingWork)
                    else -> null
                }
            } finally {
                preparationWork = saturatedAdd(preparationWork, candidate.lastMetrics.workOps)
                constructionWork = saturatedAdd(constructionWork, candidate.lastMetrics.preparationOps)
                preparationRefactorizations += candidate.lastRefactorizations
            } ?: return null
            if (!basis.validFor(next.model) || (warm == null &&
                    (basis.basicVars.indices.any { basis.basicVars[it] != next.model.n + it } ||
                        basis.status.indices.any { (basis.status[it] == VarStatus.BASIC) != (it >= next.model.n) })) ||
                (grantForPreparationOnly && warm != null &&
                    (!basis.basicVars.contentEquals(warm.basicVars) || !basis.status.contentEquals(warm.status))) ||
                token()
            ) {
                return null
            }
            preparationSuccesses++
            accepted = true
            return candidate to basis
        } catch (_: LpProjectionStop) {
            return null
        } catch (_: BasisArithmeticException) {
            return null
        } catch (primary: Throwable) {
            failure = primary
            throw primary
        } finally {
            preparationWork = saturatedAdd(preparationWork, projection.work)
            preparationAllocation = saturatedAdd(preparationAllocation, projection.allocation)
            reservedConstructionWork = saturatedAdd(reservedConstructionWork, constructionBound)
            if (!accepted && candidate != null) {
                closeRejectedCandidate(candidate, recordRejectedAppendWork, failure)
            }
        }
    }

    @Suppress("TooGenericExceptionCaught")
    private fun closeRejectedCandidate(candidate: RetainedLpSolver, recordWork: Boolean, primary: Throwable?) {
        var failure = primary
        if (recordWork) {
            try {
                recordAppendWork((candidate as? PersistentLpSolver)?.basisLifecycleWork)
            } catch (telemetry: Throwable) {
                appendUnknownWork = saturatedAdd(appendUnknownWork, 1)
                if (failure == null) failure = telemetry else failure.addSuppressed(telemetry)
            }
        }
        closeOwner(candidate, failure)
        if (primary == null && failure != null) throw failure
    }

    private fun closeOwner(owner: RetainedLpSolver, primary: Throwable? = null) {
        try {
            owner.close()
        } catch (failure: Throwable) {
            if (primary == null) throw failure
            primary.addSuppressed(failure)
        } finally {
            closedOwners++
        }
    }

    private fun componentPricing(part: LpModel, columns: Int, rowOnlyRows: Int): LpPricingOptions =
        pricing.componentShare(part.n, columns, rowOnlyRows)

    override fun close() {
        requireAvailable()
        if (closed) return
        discardFloatProgress()
        closed = true
        continuationCache.clear()
        checkedResults.declineStorage()
        lastResult = null
        val current = solver
        solver = null
        if (current != null) closeOwner(current)
    }
}
