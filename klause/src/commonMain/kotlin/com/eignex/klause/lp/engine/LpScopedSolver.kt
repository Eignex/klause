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
    private val componentAdmission: LpComponentAdmission? = null,
    private val monolithicPreparationWork: Long? = null,
    private var preparationAllocationLimit: Long = Long.MAX_VALUE,
    private val structuralPreparationAllowance: (() -> Long?)? = null,
) : AutoCloseable {
    private val queryOwner = context.onQuery?.let { Any() }
    private var querySequence = 0L
    private val continuationCache = LpExactContinuationCache()
    private val checkedResults = LpCounterResults()
    internal val refinementCache = LpRefinementCache()
    internal val pointRecoveryCache = LpRefinementCache()
    private var trail = LpBoundTrail(initial)
    private var solver: RetainedLpSolver? = null
    private var declinedComponentMatrix: ExactLpModel? = null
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
    private var lastPartialModel: ExactLpModel? = null
    private var lastPartialStrictMarginColumn: Int = -1
    private var lastPartialPolicy: LpCertificationPolicy? = null
    private var lastPartialResult: CertifiedLpResult? = null
    private var partialBoundDimensionDeclinedRevision: Long = -1L
    private var partialBoundDimensionDeclinedCoords: Int = -1
    private var partialBoundDimensionDeclinedEntries: Int = -1
    private var failedDirectDualRevision: Long = -1L
    private var failedDirectDualPopRevision: Long = -1L
    private var failedDirectDualObjective: ExactLpObjective? = null
    private var failedDirectDuals: DoubleArray? = null
    private var failedDirectDualColumn: Int = -1
    private var failedDirectDualUpper: Boolean = false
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
    private var componentScalarStages = 0L
    private var componentScalarCopies = 0L
    private var componentScalarAdoptions = 0L
    private var componentRowStages = 0L
    private var componentJoinStages = 0L
    private var pendingAppendSolveWork: Long? = null
    private var pendingAppendSolveWorkComplete = false
    private var pendingAppendSolve = false
    private var pendingAppendSolveOwner: RetainedLpSolver? = null

    val state: LpExactState get() = trail.state
    val componentOwnerIdentity: Any? get() = (solver as? ComponentLpSolver)?.identity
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
        appendBasisWork, appendUnknownWork, reservedConstructionWork, constructionWork,
        componentScalarStages, componentRowStages, componentJoinStages, componentScalarCopies,
        preparationAllocation, componentScalarAdoptions,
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
        require(monolithicPreparationWork == null || monolithicPreparationWork >= 0L)
    }

    fun prepare(token: ExecutionControl = cancellation): Boolean = prepare(token, null)

    fun prepare(token: ExecutionControl, workAllowance: Long?): Boolean {
        requireAvailable()
        if (closed || token() || state.model.m > maxRetainedRows) return false
        if (solver != null) return true
        if (workAllowance != null && workAllowance <= 0L) return false
        val componentBudget = preparationCeiling(workLimit, workAllowance)
        val ordinaryBudget = preparationCeiling(monolithicPreparationWork ?: workLimit, workAllowance)
        solver = prepared(state, token, workBudget = componentBudget, ordinaryBudget = ordinaryBudget)?.first
            ?: return false
        return true
    }

    private fun preparationCeiling(limit: Long, offered: Long? = null): Long =
        minOf(if (limit == 0L) Long.MAX_VALUE else limit, offered ?: Long.MAX_VALUE)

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

    fun pushToDepth(targetDepth: Int, token: ExecutionControl, onPush: (requiresSnapshot: Boolean) -> Unit): Boolean {
        val depth = state.depth
        if (targetDepth <= depth) return targetDepth == depth
        val added = targetDepth - depth
        if (added == 1 || preparationRestricted) {
            while (state.depth < targetDepth) {
                onPush(true)
                if (!push(token)) return false
            }
            return true
        }
        // Empty scopes all retain the same assertion prefix and numerical model.
        onPush(true)
        var additionalAttempts = 0L
        return try {
            val advanced = edit(token) { trail ->
                trail.pushToDepth(targetDepth, token) {
                    onPush(false)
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
        refinementLimits: LpRefinementLimits? = null,
        sparsePointRecovery: Boolean = false,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        completeUnbounded: Boolean = true,
        boundTarget: BigFraction? = null,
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
        val tryRetained = warm == null && pendingFloat == null && !context.numericalDeductions &&
            context.certificationPolicy === ProductionLpCertificationPolicy &&
            (claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION) &&
            continuationCache.continuation?.canRebind == true
        val observation = observer?.takeIf { tryRetained && it !is LpClaimObservation }
            ?.let { LpClaimObservation(claim, it) }
        val proofObserver = observation ?: observer
        if (tryRetained) {
            val current = state
            tryRetainedFeasibility(token, continuationLimits, fullContinuation, proofObserver, claim)?.let {
                observation?.finish(it)
                if (token() || state !== current) return null
                lastResult = it
                lastMetrics = LpSolveMetrics()
                lastFloatTermination = null
                return it
            }
            if (token()) {
                observation?.finish("CANCELLED")
                return null
            }
        }
        val float = LpPhaseTimer(observer.takeUnless { context.numericalDeductions }, LpSolvePhase.SCOPED_FLOAT)
        val attempt = solveFloat(warm, token)
        lastFloatTermination?.let { float.finish(it.name, lastMetrics.workOps, lastMetrics.pivots) }
        if (attempt == null) {
            observation?.finish(if (token()) "CANCELLED" else "NO_RESULT")
            return null
        }
        // Exact completion behind an unbounded float ray settles a feasible point, never a bound along that ray.
        if (!completeUnbounded && lastFloatTermination == LpFloatTermination.UNBOUNDED_CANDIDATE) {
            observation?.finish("UNBOUNDED")
            return null
        }
        val working = requireNotNull(state.ownerWorkingModel())
        val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
        val certified = certifyLpResult(
            working,
            attempt.first,
            attempt.second,
            token,
            policy = context.certificationPolicy,
            counterResults = counterResults ?: checkedResults,
            continuationCache = continuationCache,
            continuationLimits = continuationLimits,
            fullContinuation = fullContinuation,
            observer = proofObserver,
            sparsePointRecovery = sparsePointRecovery,
            claim = claim,
            refinement = LpRefinementRequest(
                this,
                refinementCache,
                refinementLimits ?: context.refinementLimits(certWork),
                workLimit,
                iterationLimit,
                preparationWork,
                lastMetrics,
                onBasisVerification = context.onRefinementBasisVerification,
            ),
            reconstructionLimits = context.reconstructionLimits(working, certWork),
            basisLimits = context.basisLimits,
            boundTarget = boundTarget,
        )
        observation?.finish(certified, certified.certificationReused)
        if (token()) return null
        lastResult = certified
        return certified
    }

    // Partial search nodes only need exact certification on contradictions; a feasible float solution
    // (with positive margin when strict rows are present) returns without exact primal recovery.
    @Suppress("TooGenericExceptionCaught")
    fun solvePartialConflict(
        token: ExecutionControl = cancellation,
        strictMarginColumn: Int = -1,
        counterResults: LpCounterResults? = null,
        continuationLimits: ExactContinuationLimits = this.continuationLimits,
        fullContinuation: Boolean = true,
        observer: LpCertificationObserver? = null,
        refinementLimits: LpRefinementLimits? = null,
    ): CertifiedLpResult? {
        requireAvailable()
        if (closed || token()) {
            lastMetrics = LpSolveMetrics()
            return null
        }
        if (state.conflict != null) discardFloatProgress()
        certifyBoundConflict(state, token, context.certificationPolicy, observer, LpClaim.CONTRADICTION)?.let {
            if (token()) return null
            clearPartialCache()
            lastResult = it
            lastMetrics = LpSolveMetrics()
            lastFloatTermination = null
            return it
        }
        reusedPartialResult(strictMarginColumn)?.let { cached ->
            lastResult = cached
            lastMetrics = LpSolveMetrics()
            lastFloatTermination = null
            return cached
        }
        val float = LpPhaseTimer(observer.takeUnless { context.numericalDeductions }, LpSolvePhase.SCOPED_FLOAT)
        val attempt = solveFloat(null, token)
        lastFloatTermination?.let { float.finish(it.name, lastMetrics.workOps, lastMetrics.pivots) }
        if (attempt == null) {
            clearPartialCache()
            return null
        }
        val floatRes = attempt.second
        val claim = if (floatRes != null) {
            if (!floatRes.optimal || strictMarginColumn < 0 ||
                (strictMarginColumn < floatRes.primal.size &&
                    floatRes.primal[strictMarginColumn] > lpIntegralityTolerance(context.feasibilityTolerance))
            ) {
                val quick = CertifiedLpResult(floatRes, null, null, null, null, false, { null })
                rememberPartialResult(state.model, strictMarginColumn, quick)
                lastResult = quick
                return quick
            }
            LpClaim.BOUND
        } else {
            LpClaim.CONTRADICTION
        }
        if (claim == LpClaim.BOUND && floatRes != null && partialBoundDimensionDeclined()) {
            return solveDirectPartialBound(attempt.first, floatRes, strictMarginColumn, counterResults, observer, token)
        }
        val working = requireNotNull(state.ownerWorkingModel())
        val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
        val limits = context.reconstructionLimits(working, certWork)
        val certified = certifyLpResult(
            working,
            attempt.first,
            floatRes,
            token,
            policy = context.certificationPolicy,
            counterResults = counterResults ?: checkedResults,
            continuationCache = continuationCache,
            continuationLimits = continuationLimits,
            fullContinuation = fullContinuation,
            observer = observer,
            sparsePointRecovery = false,
            claim = claim,
            refinement = LpRefinementRequest(
                this,
                refinementCache,
                refinementLimits ?: context.refinementLimits(certWork),
                workLimit,
                iterationLimit,
                preparationWork,
                lastMetrics,
                onBasisVerification = context.onRefinementBasisVerification,
            ),
            reconstructionLimits = limits,
            basisLimits = context.basisLimits,
            boundTarget = BigFraction.ZERO,
        )
        if (token()) {
            clearPartialCache()
            return null
        }
        if (claim == LpClaim.BOUND && certified.bound == null &&
            certified.reconstruction?.decline == ReconstructionDecline.DIMENSION
        ) {
            partialBoundDimensionDeclinedRevision = state.matrixRevision
            partialBoundDimensionDeclinedCoords = limits.maxCoordinates
            partialBoundDimensionDeclinedEntries = limits.maxEntries
        }
        rememberPartialResult(state.model, strictMarginColumn, certified)
        lastResult = certified
        return certified
    }

    private fun reusedPartialResult(strictMarginColumn: Int): CertifiedLpResult? {
        if (pendingFloat != null || state.conflict != null ||
            context.certificationPolicy !== ProductionLpCertificationPolicy ||
            lastPartialModel !== state.model ||
            lastPartialStrictMarginColumn != strictMarginColumn ||
            lastPartialPolicy !== context.certificationPolicy
        ) {
            return null
        }
        return lastPartialResult
    }

    private fun partialBoundDimensionDeclined(): Boolean {
        val explicit = context.reconstructionLimits ?: return false
        return context.certificationPolicy === ProductionLpCertificationPolicy &&
            state.matrixRevision == partialBoundDimensionDeclinedRevision &&
            explicit.maxCoordinates <= partialBoundDimensionDeclinedCoords &&
            explicit.maxEntries <= partialBoundDimensionDeclinedEntries
    }

    private fun solveDirectPartialBound(
        solver: LpSolver,
        floatRes: FloatLpResult,
        strictMarginColumn: Int,
        counterResults: LpCounterResults?,
        observer: LpCertificationObserver?,
        token: ExecutionControl,
    ): CertifiedLpResult? {
        val working = requireNotNull(state.ownerWorkingModel())
        val direct = if (isKnownFailedDirectDual(floatRes.duals)) {
            null
        } else {
            var missingColumn = -1
            var missingUpper = false
            val checked = certifyLpBound(
                working, floatRes.duals, observer, context.certificationPolicy, token,
            ) { column, upper ->
                missingColumn = column
                missingUpper = upper
            } ?: (solver as? ComponentLpSolverCapability)?.exactBound(observer, context.certificationPolicy)
            if (checked == null && missingColumn >= 0 && !token()) {
                failedDirectDualRevision = state.matrixRevision
                failedDirectDualPopRevision = state.popRevision
                failedDirectDualObjective = state.model.objective
                failedDirectDuals = floatRes.duals.copyOf()
                failedDirectDualColumn = missingColumn
                failedDirectDualUpper = missingUpper
            }
            checked
        }
        if (token()) {
            clearPartialCache()
            return null
        }
        val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
        val bound = certifyLpBoundAtTarget(
            working, floatRes, direct, BigFraction.ZERO,
            context.reconstructionLimits(working, certWork), token, observer,
            context.certificationPolicy,
        )
        if (token()) {
            clearPartialCache()
            return null
        }
        val certified = CertifiedLpResult(floatRes, bound, null, null, null, working.hasIntegralObjective(), { null })
        if (bound != null) {
            (counterResults ?: checkedResults).remember(working, certified, context.certificationPolicy)
        }
        rememberPartialResult(state.model, strictMarginColumn, certified)
        lastResult = certified
        return certified
    }

    private fun isKnownFailedDirectDual(duals: DoubleArray): Boolean {
        val previous = failedDirectDuals ?: return false
        if (state.matrixRevision != failedDirectDualRevision ||
            state.popRevision != failedDirectDualPopRevision ||
            state.model.objective !== failedDirectDualObjective ||
            failedDirectDualColumn !in 0 until state.model.numVars ||
            !duals.contentEquals(previous)
        ) {
            return false
        }
        val bounds = state.model.effectiveBounds(failedDirectDualColumn)
        return if (failedDirectDualUpper) bounds.upper == null else bounds.lower == null
    }

    private fun clearDirectDualCache() {
        failedDirectDualRevision = -1L
        failedDirectDualPopRevision = -1L
        failedDirectDualObjective = null
        failedDirectDuals = null
        failedDirectDualColumn = -1
        failedDirectDualUpper = false
    }

    private fun clearPartialCache() {
        lastPartialModel = null
        lastPartialStrictMarginColumn = -1
        lastPartialPolicy = null
        lastPartialResult = null
    }

    private fun rememberPartialResult(
        model: ExactLpModel,
        strictMarginColumn: Int,
        result: CertifiedLpResult,
    ) {
        val refuting = result.verdict == LpVerdict.INFEASIBLE ||
            (strictMarginColumn >= 0 && result.lowerBound?.let { it >= BigFraction.ZERO } == true)
        if (context.certificationPolicy === ProductionLpCertificationPolicy &&
            result.float?.optimal == true && !refuting
        ) {
            lastPartialModel = model
            lastPartialStrictMarginColumn = strictMarginColumn
            lastPartialPolicy = context.certificationPolicy
            lastPartialResult = result
        } else {
            clearPartialCache()
        }
    }

    private fun tryRetainedFeasibility(
        token: ExecutionControl,
        limits: ExactContinuationLimits,
        fullEffort: Boolean,
        observer: LpCertificationObserver?,
        claim: LpClaim,
    ): CertifiedLpResult? {
        val current = state
        val remaining = continuationCache.remaining(limits)
        val allowance = token.admission?.quotaRemaining?.coerceAtLeast(0L) ?: Long.MAX_VALUE
        val offered = limits.copy(
            maxWork = saturatedAdd(continuationCache.usedWork, minOf(remaining.maxWork, allowance) / 4L),
            maxAllocation = saturatedAdd(continuationCache.usedAllocation, remaining.maxAllocation / 4L),
        )
        val continued = continueRetainedExactLp(current, continuationCache, token, offered, fullEffort) ?: return null
        if (observer == null) {
            token.charge(continued.metrics.work)
        } else {
            observer.observeContinuation(continued.metrics)
        }
        val witness = continued.witness?.takeIf {
            claim == LpClaim.FEASIBLE_COMPLETION && it.certifiesBounds(current, limits.maxBits)
        }
        val conflict = continued.conflict.takeIf { continued.support?.state === current }
        val accepted = !token() && state === current && (witness != null || conflict != null)
        observer?.observe(LpCertifier.RATIONAL, accepted, LpCertifierCost.Reported)
        observer?.observePhase(LpPhaseMetrics(
            LpSolvePhase.EXACT_LADDER,
            if (accepted) "PREFLOAT_EXACT_RETAINED_ACCEPTED" else "PREFLOAT_EXACT_RETAINED_DECLINED",
            continued.metrics.elapsedNs,
            continued.metrics.work,
        ))
        if (!accepted) return null
        return CertifiedLpResult(null, null, witness, null, conflict, false, { null },
            conflictSupport = continued.support.takeIf { conflict != null }, continuation = continued.metrics)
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

    fun directionalBounds(
        source: LpProbeSource, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        limits: ReconstructionLimits, token: ExecutionControl,
        observe: (LpProbeMetrics) -> Unit,
    ): LpDirectionalBounds? {
        val current = solver
        fun decline(): LpProbeDecline? = when {
            token() -> LpProbeDecline.CANCELLED
            closed || current !is LpDirectionalValueSolver || current !== solver -> LpProbeDecline.OWNER
            workingActive || pendingFloat != null -> LpProbeDecline.BUSY
            state !== source.model.exactState -> LpProbeDecline.STALE_POINT
            else -> null
        }
        val before = decline()
        if (before != null) {
            observe(LpProbeMetrics(0L, 0L, 0, before))
            return null
        }
        val bounds = (current as LpDirectionalValueSolver).directionalBounds(
            source, column, split, allowance, minimumGain, limits, proofPolicy, token, observe,
        ) ?: return null
        val after = decline()
        if (after != null) {
            observe(LpProbeMetrics(0L, 0L, 0, after))
            return null
        }
        return bounds
    }

    fun numericalDirectionalBounds(
        point: LpModel, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        token: ExecutionControl, directions: LpProbeDirections, retainDeductions: Boolean,
        observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds? {
        val current = solver as? LpDirectionalValueSolver ?: return null
        fun currentPoint(): Boolean = context.numericalDeductions && !closed && !workingActive &&
            pendingFloat == null && current === solver && state === point.exactState && !token()
        if (!currentPoint()) return null
        return current.numericalDirectionalBounds(
            point, column, split, allowance, minimumGain, token, directions, retainDeductions, observe,
        )?.takeIf { currentPoint() }
    }

    // Whether the ray of the last infeasible float solve refutes the current rows and bounds beyond the rounding its
    // terms carry (and any per-row feasibility slack). The simplex stops under scaled tolerances, which widely ranged
    // coefficients can defeat.
    fun floatRayRefutes(token: ExecutionControl = cancellation, rowSlack: DoubleArray? = null): Boolean {
        requireAvailable()
        val ray = solver?.infeasibleRay ?: return false
        val model = state.ownerWorkingModel() ?: return false
        return floatRayRefutes(model, ray, token, rowSlack, context.feasibilityTolerance)
    }

    fun solveFloat(
        warm: Basis? = null,
        token: ExecutionControl = cancellation,
        allowance: LpFloatAllowance? = null,
    ): Pair<LpSolver, FloatLpResult?>? {
        require(warm == null || allowance == null) { "an explicit allowance requires retained factors" }
        return solveFloatQuery(warm, token, allowance)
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
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        discardFloatProgress()
        lastResult = null
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        val previous = solver
        if (!prepare(token)) return null
        val current = requireNotNull(solver)
        var failure: Throwable? = null
        var solveStarted = false
        val result = try {
            try {
                if (!adoptPrepared(current, state, token)) return null
                solveStarted = true
                val queryAllowance = allowance ?: if (current is ComponentLpSolver) {
                    LpFloatAllowance(workLimit, iterationLimit)
                } else null
                observeFloatQuery(current, current === previous, queryAllowance, token, LpQueryRoute.SCOPED_FLOAT)
                when {
                    warm == null || current is ComponentLpSolver -> current.resolveBounds(queryAllowance)
                    allowance != null && current is PersistentLpSolver ->
                        current.withFloatAllowance(allowance) { current.solve(warm) }
                    else -> current.solve(warm)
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
            allowance?.work ?: workLimit, null, 0.0, false, null,
            if (current is ComponentLpSolverCapability) componentPricing() else pricing,
            if (componentAdmission == null) componentSplit else current is ComponentLpSolverCapability,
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
                // A component has no composite pending refresh receipt. Keep its reserved construction charge.
                if (current is PersistentLpSolver) constructionBound = bound
                return adoptPrepared(current, next, token, projection)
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

    private fun adoptPrepared(
        current: RetainedLpSolver,
        next: LpExactState,
        token: ExecutionControl,
        projection: LpProjectionMeter? = null,
    ): Boolean =
        try {
            if (current is ComponentLpSolver) current.adopt(next, token, projection) else current.adopt(next, token)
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

    internal fun <T> withinPreparation(grant: LpCertificationGrant, block: () -> T): T {
        val work = preparationWorkLimit
        val allocation = preparationAllocationLimit
        restrictPreparation(grant)
        return try {
            block()
        } finally {
            preparationWorkLimit = work
            preparationAllocationLimit = allocation
        }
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
        clearPartialCache()
        clearDirectDualCache()
        require(working.source === state) { "working model belongs to another source state" }
        require(allowance == null || (allowance.work > 0L && allowance.iterations > 0))
        val childWork = allowance?.work?.let { if (workLimit > 0L) minOf(it, workLimit) else it } ?: workLimit
        val childIterations = allowance?.iterations?.let {
            if (iterationLimit > 0) minOf(it, iterationLimit) else it
        } ?: iterationLimit
        val childMonolithicPreparationWork = monolithicPreparationWork?.let {
            if (allowance == null) it else preparationCeiling(it, allowance.work)
        }
        // Funded corrections carry a whole-model warm basis and meter a single numerical owner.
        val childSplit = componentSplit && allowance == null
        val scopeToken = cancellation or token
        val child = LpScopedSolver(
            working.state, scopeToken, context, refactorUpdateLimit, childIterations, childWork,
            trackDegeneracy, maxRetainedRows, pricing, childSplit, componentAdmission.takeIf { childSplit },
            childMonolithicPreparationWork,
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
        val liveGrant = structuralPreparationAllowance?.invoke()?.coerceAtLeast(0L)
        val ownedGrant = if (preparationWorkLimit == Long.MAX_VALUE) Long.MAX_VALUE
        else (preparationWorkLimit - preparationWork).coerceAtLeast(0L)
        val preparationGrant = minOf(liveGrant ?: Long.MAX_VALUE, ownedGrant)
        if (preparationGrant == 0L) return false
        if (preparationGrant == Long.MAX_VALUE && !next.state.canProjectWorkingModel(token)) {
            if (token()) return false
            retireNumerical()
            if (token()) return false
            publish(next)
            return true
        }
        var replacementWorkLimit = preparationCeiling(workLimit, preparationGrant)
        var ordinaryWorkLimit = preparationCeiling(monolithicPreparationWork ?: workLimit, preparationGrant)
        val components = solver as? ComponentLpSolver
        // The incremental component append has no caller-funded allocation meter.
        if (append && compaction == null && components != null && !preparationRestricted) {
            preparationAttempts++
            val adopted = appendComponentRows(next.state, components, token, replacementWorkLimit)
            if (adopted) {
                preparationSuccesses++
                publish(next)
                return true
            }
            solver = null
            closeOwner(components)
            components.lastLocalEditDecline?.let { componentAdmission?.declinedEdit(it) }
            val spent = components.lastMetrics.workOps
            if (replacementWorkLimit != Long.MAX_VALUE) {
                replacementWorkLimit = (replacementWorkLimit - spent).coerceAtLeast(0L)
            }
            if (ordinaryWorkLimit != Long.MAX_VALUE) {
                ordinaryWorkLimit = (ordinaryWorkLimit - spent).coerceAtLeast(0L)
            }
            if (replacementWorkLimit == 0L && ordinaryWorkLimit == 0L) return false
        }
        if (append) solver?.let { recordPendingAppendSolve(it) }
        val warm = if (append) {
            (solver as? PersistentLpSolver)?.retainedBasis()?.extended(state.model, next.state.model)
        } else null
        val expected = if (compaction != null) {
            // Seat the disappearing logicals in an isolated old-size owner before deleting their slots.
            val beforeStaging = preparationWork
            val staging = prepared(state, token, workBudget = replacementWorkLimit,
                ordinaryBudget = ordinaryWorkLimit) ?: return false
            if (liveGrant != null) {
                val remaining = (liveGrant - (preparationWork - beforeStaging)).coerceAtLeast(0L)
                replacementWorkLimit = minOf(replacementWorkLimit, remaining)
                ordinaryWorkLimit = minOf(ordinaryWorkLimit, remaining)
            }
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
        val prepareComponents = componentSplit && solver == null && compaction == null
        val replacement = prepared(next.state, token, append, warm, replacementWorkLimit, ordinaryWorkLimit,
            allowComponents = prepareComponents) ?: return false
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
        val factory = context.engineFactory
        val adoptScalars = (factory as? LpScalarAdoptionFactory)?.let { it::prepareScalarAdoption }
        val fork = (factory as? LpScalarForkFactory)?.takeIf { adoptScalars == null }
        components.appendLocalRows(next, token, workBudget, componentAdmission, fork = fork?.let { copying ->
            { source, previous, model, warm, childToken, staging ->
                copying.newScalarFork(source, previous, model, warm, childToken, staging,
                    componentPricing(model, next.model.n, components.rowOnlyRows))
            }
        }, adoptScalars = adoptScalars) { part, childToken, childWork ->
            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                childWork, trackDegeneracy, context.engineFactory,
                componentPricing(part, next.model.n, components.rowOnlyRows), context.feasibilityTolerance)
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
        componentScalarStages += components.lastMetrics.componentScalarStages
        componentScalarCopies += components.lastMetrics.componentScalarCopies
        componentScalarAdoptions += components.lastMetrics.componentScalarAdoptions
        componentRowStages += components.lastMetrics.componentRowStages
        componentJoinStages += components.lastMetrics.componentJoinStages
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
        workBudget: Long = preparationCeiling(workLimit),
        ordinaryBudget: Long = preparationCeiling(monolithicPreparationWork ?: workLimit),
        allowComponents: Boolean = componentSplit,
    ): Pair<RetainedLpSolver, Basis>? {
        preparationAttempts++
        var candidate: RetainedLpSolver? = null
        var accepted = false
        var failure: Throwable? = null
        val remainingPreparation = if (preparationWorkLimit == Long.MAX_VALUE) Long.MAX_VALUE
        else (preparationWorkLimit - preparationWork).coerceAtLeast(0L)
        val componentBudget = minOf(workBudget, remainingPreparation)
        val fallbackBudget = minOf(ordinaryBudget, remainingPreparation)
        val projection = LpProjectionMeter(
            workLimit = componentBudget,
            allocationLimit = (preparationAllocationLimit - preparationAllocation).coerceAtLeast(0L),
            cancellation = token,
        )
        var constructionBound = 0L
        var constructionStarted = false
        var constructionReported = false
        try {
            if (token() || next.model.m > maxRetainedRows) return null
            var inspectComponents = allowComponents && componentBudget > 0L && warm == null &&
                next.model.n > 0 && next.model.m >= 2 &&
                declinedComponentMatrix?.sameMatrix(next.model) != true
            if (inspectComponents && componentAdmission != null) {
                val inspectionWork = next.model.n.toLong() + 1L
                if (inspectionWork > componentBudget) {
                    inspectComponents = false
                } else {
                    projection.reserve(inspectionWork, 0L, matrix = false)
                    val entries = (0 until next.model.n).sumOf { next.model.columnEntries(it).size.toLong() }
                    if (!componentAdmission.inspect(next.model.n, next.model.m,
                            entries.coerceAtMost(Int.MAX_VALUE.toLong()).toInt())
                    ) {
                        declinedComponentMatrix = next.model
                        inspectComponents = false
                    }
                }
            }
            // Both routes need the same numerical projection and scaling bound.
            val projectionBudget = if (inspectComponents) maxOf(componentBudget, fallbackBudget) else fallbackBudget
            projection.setWorkLimit(projectionBudget)
            val working = next.ownerWorkingModel(projection)?.also {
                // The numerical owner refreshes its scaled vectors while adopting this state.
                projection.reserveVectors(next.model)
                // The reserved scaling bound competes with decomposition and numerical preparation.
                val bound = LpScalingView.constructionWorkBound(it)
                projection.reserve(bound, 0L, matrix = true)
                constructionBound = bound
            } ?: return null
            if (projection.work >= projectionBudget) return null
            if (inspectComponents && projection.work < componentBudget) {
                projection.restrictWork(componentBudget)
                candidate = try {
                    componentLpSolverOrNull(
                        working, token, projection,
                        { part, childToken, rowOnlyRows ->
                            val remaining = if (componentBudget == Long.MAX_VALUE) 0L
                            else componentBudget - projection.work
                            if (componentBudget != Long.MAX_VALUE && remaining <= 0L) throw LpProjectionStop()
                            constructionStarted = true
                            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                                remaining, trackDegeneracy, context.engineFactory,
                                componentPricing(part, working.n, rowOnlyRows), context.feasibilityTolerance)
                        },
                        { parent, parts, solvers, isolated ->
                            ComponentLpSolver(
                                parent, parts, solvers, isolated, context.numericalDeductions,
                                context.feasibilityTolerance,
                            )
                        },
                        accept = componentAdmission?.let { admission ->
                            object : LpComponentAdmission {
                                override val ownerMergeWork: Long get() = admission.ownerMergeWork

                                override fun inspect(columns: Int, rows: Int, entries: Int): Boolean =
                                    admission.inspect(columns, rows, entries).also {
                                        if (!it) declinedComponentMatrix = next.model
                                    }

                                override fun accepts(shape: LpComponentShape): Boolean = admission.accepts(shape).also {
                                    if (!it) declinedComponentMatrix = next.model
                                }
                            }
                        },
                    )
                } catch (_: LpProjectionStop) {
                    if (monolithicPreparationWork == null || token() || token.admission?.exhausted == true) return null
                    null
                }
            }
            val selectedBudget = if (candidate == null) fallbackBudget else componentBudget
            val remainingWork = if (selectedBudget == Long.MAX_VALUE) 0L else selectedBudget - projection.work
            if (selectedBudget != Long.MAX_VALUE && remainingWork <= 0L) return null
            if (candidate == null) {
                if (token() || token.admission?.exhausted == true) return null
                constructionStarted = true
                candidate = newPersistentLpSolver(
                    working,
                    token,
                    refactorUpdateLimit,
                    iterationLimit,
                    remainingWork,
                    trackDegeneracy,
                    context.engineFactory,
                    pricing,
                    context.feasibilityTolerance,
                )
            }
            createdOwners++
            peakOwners = maxOf(peakOwners, createdOwners - closedOwners)
            if (!candidate.adopt(next, token)) return null
            val basis = withLpPreparationReport(report = {
                val reported = candidate.lastMetrics
                preparationWork = saturatedAdd(preparationWork, reported.workOps)
                constructionReported = when (val current = candidate) {
                    is ComponentLpSolver -> current.constructionReportComplete
                    else -> reported.preparationOps > 0L
                }
                if (constructionReported) constructionWork = saturatedAdd(constructionWork, reported.preparationOps)
                preparationRefactorizations += candidate.lastRefactorizations
            }) {
                when (val current = candidate) {
                    is PersistentLpSolver -> if (warm == null) current.prepareLogicals(token) else
                        current.prepareBasis(warm, token)
                    is ComponentLpSolver -> current.prepareLogicals(token, remainingWork)
                    else -> null
                }
            } ?: return null
            if (!basis.validFor(next.model) || (warm == null &&
                    (basis.basicVars.indices.any { basis.basicVars[it] != next.model.n + it } ||
                        basis.status.indices.any { (basis.status[it] == VarStatus.BASIC) != (it >= next.model.n) })) ||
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
            if (!constructionStarted || constructionReported) {
                reservedConstructionWork = saturatedAdd(reservedConstructionWork, constructionBound)
            }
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

    private fun componentPricing(): LpPricingOptions = componentAdmission?.let {
        pricing.copy(basisEntryLimit = minOf(pricing.basisEntryLimit, it.basisEntryLimit),
            basisWorkLimit = minOf(pricing.basisWorkLimit, it.basisWorkLimit))
    } ?: pricing

    private fun componentPricing(part: LpModel, columns: Int, rowOnlyRows: Int): LpPricingOptions =
        componentPricing().componentShare(part.n, columns, rowOnlyRows)

    override fun close() {
        requireAvailable()
        if (closed) return
        discardFloatProgress()
        closed = true
        continuationCache.clear()
        checkedResults.declineStorage()
        clearPartialCache()
        clearDirectDualCache()
        lastResult = null
        val current = solver
        solver = null
        if (current != null) closeOwner(current)
    }
}
