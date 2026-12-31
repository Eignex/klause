package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.basis.BasisArithmeticException
import com.eignex.klause.simplex.basis.BasisOperationWork
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.WorkStep
import com.eignex.klause.util.includingStop
import com.eignex.klause.util.pollStop
import com.eignex.klause.util.runFinally
import com.eignex.klause.util.suppressing
import com.eignex.klause.util.workScheduled
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs

@Suppress("TooGenericExceptionCaught") // Ownership boundaries preserve arbitrary primary and cleanup failures.
internal class LpScopedSolver(
    initial: LpExactState,
    private val cancellation: ExecutionControl = ExecutionControl.Never,
    private val context: LpSolveContext = LpSolveContext.Production,
    private val refactorUpdateLimit: Int = context.tuning.defaultRefactorUpdateLimit,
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
    private val continuationCache = LpExactContinuationCache()
    private val retainedFeasibilityBackoff = ExponentialAttemptBackoff(
        context.tuning.retainedFeasibilityBackoffThreshold,
        context.tuning.retainedFeasibilityBackoffInitial,
        context.tuning.retainedFeasibilityBackoffMax,
    )
    private var retainedBackoffTableau: Any? = null
    private val strictEndpointBasisBackoff = ExponentialAttemptBackoff(
        context.tuning.strictEndpointBasisBackoffThreshold,
        context.tuning.strictEndpointBasisBackoffInitial,
        context.tuning.strictEndpointBasisBackoffMax,
    )
    private val checkedResults = LpCounterResults()
    internal val refinementCache = LpRefinementCache()
    internal val pointRecoveryCache = LpRefinementCache()
    private var trail = LpBoundTrail(initial)
    private var solver: RetainedLpSolver? = null
    private var declinedComponentMatrix: ExactLpModel? = null
    private class PendingFloat(val cursor: WorkCursor<FloatLpResult?>, var allowance: LpFloatAllowance?) {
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
    val hasRetainedFactors: Boolean get() = !closed && pendingFloat == null && solver?.hasRetainedFactors == true
    val pendingFloatWork: Long
        get() = pendingFloat?.let { pending ->
            ((solver as? ResumableLpSolver)?.currentWork ?: 0L) - pending.reported.workOps
        }?.coerceAtLeast(0L) ?: 0L
    val floatFundingStopped: Boolean get() = floatPaused &&
        (lastFloatTermination == LpFloatTermination.WORK || lastFloatTermination == LpFloatTermination.PIVOTS)

    // Whether the last float solve left factors the next one can start from.
    val lastFloatKeptFactors: Boolean get() = when (lastFloatTermination) {
        LpFloatTermination.OPTIMAL_CANDIDATE, LpFloatTermination.INFEASIBLE_CANDIDATE -> true
        LpFloatTermination.PIVOTS, LpFloatTermination.WORK -> hasRetainedFactors
        else -> false
    }

    private class PartialResult(
        val model: ExactLpModel,
        val strictMarginColumn: Int,
        val allowBoundReconstruction: Boolean,
        val result: CertifiedLpResult,
    )

    private var lastPartial: PartialResult? = null
    private var partialBoundDimensionDeclinedRevision: Long = -1L
    private var partialBoundDimensionDeclinedCoords: Int = -1
    private var partialBoundDimensionDeclinedEntries: Int = -1

    // Tracks the single bound side on each multiplier row where `objectiveMultipliers` may clamp to slack cost.
    private class ClampingSlackWatch(
        private val rows: IntArray,
        private val clampUpper: BooleanArray,
        private val sidePresent: BooleanArray,
    ) {
        fun matches(source: ExactLpModel): Boolean {
            for (index in rows.indices) {
                val slack = source.effectiveBounds(source.n + rows[index])
                val present = if (clampUpper[index]) slack.upper != null else slack.lower != null
                if (present != sidePresent[index]) return false
            }
            return true
        }

        companion object {
            val EMPTY = ClampingSlackWatch(IntArray(0), BooleanArray(0), BooleanArray(0))

            fun capture(source: ExactLpModel, multipliers: List<BigFraction>): ClampingSlackWatch {
                val rows = IntArrayList()
                for (row in multipliers.indices) {
                    if (multipliers[row].compareTo(source.objective.cost(source.n + row).value) != 0) {
                        rows.add(row)
                    }
                }
                if (rows.isEmpty()) return EMPTY
                val rowArray = rows.toIntArray()
                val clampUpper = BooleanArray(rowArray.size)
                val sidePresent = BooleanArray(rowArray.size)
                for (index in rowArray.indices) {
                    val row = rowArray[index]
                    val upperSide = multipliers[row] > source.objective.cost(source.n + row).value
                    val slack = source.effectiveBounds(source.n + row)
                    clampUpper[index] = upperSide
                    sidePresent[index] = if (upperSide) slack.upper != null else slack.lower != null
                }
                return ClampingSlackWatch(rowArray, clampUpper, sidePresent)
            }
        }
    }

    // Float duals whose bound failed on one missing column side, which fails again until that side appears
    // or a clamping-eligible slack side changes whether `objectiveMultipliers` clamps that row.
    private class FailedDirectDual(
        state: LpExactState,
        val duals: DoubleArray,
        val column: Int,
        val upper: Boolean,
        multipliers: List<BigFraction>,
    ) {
        private val revision = state.matrixRevision
        private val objective = state.model.objective
        private val slackWatch = ClampingSlackWatch.capture(state.model, multipliers)

        @Suppress("ReturnCount")
        fun failsAgain(state: LpExactState, candidate: DoubleArray): Boolean {
            val source = state.model
            if (state.matrixRevision != revision || source.objective != objective ||
                column !in 0 until source.numVars ||
                (candidate !== duals && !candidate.contentEquals(duals))
            ) {
                return false
            }
            val bounds = source.effectiveBounds(column)
            if (if (upper) bounds.upper != null else bounds.lower != null) return false
            return slackWatch.matches(source)
        }
    }

    // Float duals whose support-solved target bound declined mathematically (not on budget/cancellation),
    // which fails identically while matrix, objective, duals, supported structural bound presence,
    // clamping-eligible slack sides, and missing side match.
    @Suppress("LongParameterList")
    private class FailedTargetDual(
        state: LpExactState,
        val duals: DoubleArray,
        val target: BigFraction,
        val missingColumn: Int,
        val missingUpper: Boolean,
        multipliers: List<BigFraction>?,
    ) {
        private val revision = state.matrixRevision
        private val objective = state.model.objective
        private val watchedCols = captureSupportedColumns(state.model, duals)
        private val colLowerPresent = BooleanArray(watchedCols.size) {
            state.model.effectiveBounds(watchedCols[it]).lower != null
        }
        private val colUpperPresent = BooleanArray(watchedCols.size) {
            state.model.effectiveBounds(watchedCols[it]).upper != null
        }
        private val colFixed = BooleanArray(watchedCols.size) {
            state.model.effectiveBounds(watchedCols[it]).fixed
        }
        private val slackWatch = multipliers?.let { ClampingSlackWatch.capture(state.model, it) }
            ?: ClampingSlackWatch.EMPTY

        @Suppress("ReturnCount")
        fun failsAgain(state: LpExactState, candidate: DoubleArray, requestedTarget: BigFraction): Boolean {
            val source = state.model
            if (state.matrixRevision != revision || source.objective != objective || requestedTarget != target ||
                (candidate !== duals && !candidate.contentEquals(duals))
            ) {
                return false
            }
            for (index in watchedCols.indices) {
                val b = source.effectiveBounds(watchedCols[index])
                if ((b.lower != null) != colLowerPresent[index] ||
                    (b.upper != null) != colUpperPresent[index] ||
                    b.fixed != colFixed[index]
                ) {
                    return false
                }
            }
            if (missingColumn >= 0) {
                if (missingColumn !in 0 until source.numVars) return false
                val b = source.effectiveBounds(missingColumn)
                if (if (missingUpper) b.upper != null else b.lower != null) return false
                if (!slackWatch.matches(source)) return false
            }
            return true
        }

        private companion object {
            fun captureSupportedColumns(source: ExactLpModel, duals: DoubleArray): IntArray {
                var largest = 1.0
                for (value in duals) {
                    if (!value.isFinite()) return IntArray(0)
                    val magnitude = abs(value)
                    if (magnitude > largest) largest = magnitude
                }
                val threshold = MULTIPLIER_SUPPORT_TOLERANCE * largest
                val supported = BooleanArray(duals.size) { abs(duals[it]) > threshold }
                val cols = IntArrayList()
                for (j in 0 until source.n) {
                    if (touchesSupportedRow(source, j, supported)) cols.add(j)
                }
                return cols.toIntArray()
            }

            fun touchesSupportedRow(source: ExactLpModel, column: Int, supported: BooleanArray): Boolean {
                if (!source.objective.cost(column).value.isZero) return true
                for (entry in source.columnEntries(column)) {
                    if (supported[entry.row] && !entry.number.value.isZero) return true
                }
                return false
            }
        }
    }

    private var failedDirectDual: FailedDirectDual? = null
    private var failedTargetDual: FailedTargetDual? = null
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
            primary.suppressing { close() }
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

    internal fun liveTableauRowSource(basis: Basis): TableauRowSource? {
        if (closed || workingActive || pendingFloat != null) return null
        return (solver as? TableauCutSolver)?.liveTableauRowSource(basis)
    }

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
        strictMarginColumn: Int = -1,
        allowBoundReconstruction: Boolean = true,
    ): CertifiedLpResult? {
        requireAvailable()
        if (closed || token()) {
            lastMetrics = LpSolveMetrics()
            return null
        }
        if (state.conflict != null) discardFloatProgress()
        certifyBoundConflict(state, token, context.certificationPolicy, observer, claim)?.let {
            return if (token()) null else settledWithoutFloat(it)
        }
        val activeContinuation = continuationCache.continuation
        if (activeContinuation !== retainedBackoffTableau) {
            retainedBackoffTableau = activeContinuation
            retainedFeasibilityBackoff.reset()
        }
        val retainedEligible = warm == null && pendingFloat == null && !context.numericalDeductions &&
            context.certificationPolicy === ProductionLpCertificationPolicy &&
            (claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION) &&
            activeContinuation?.canRebind == true
        val tryRetained = retainedEligible && retainedFeasibilityBackoff.shouldAttempt()
        if (retainedEligible && !tryRetained) retainedFeasibilityBackoff.recordSkipped()
        val observation = observer?.takeIf { tryRetained && it !is LpClaimObservation }
            ?.let { LpClaimObservation(claim, it) }
        val proofObserver = observation ?: observer
        if (tryRetained) {
            val current = state
            val attempt = tryRetainedFeasibility(token, continuationLimits, fullContinuation, proofObserver, claim)
            val retained = attempt.result
            if (retained != null) {
                val marginOk = strictMarginColumn < 0 ||
                    retained.verdict == LpVerdict.INFEASIBLE ||
                    retained.exactPrimal?.getOrNull(strictMarginColumn)?.signum() == 1
                if (marginOk) {
                    retainedFeasibilityBackoff.recordAccepted()
                    observation?.finish(retained)
                    return if (token() || state !== current) null else settledWithoutFloat(retained)
                }
                if (!token()) retainedFeasibilityBackoff.recordDeclined()
            } else if (attempt.attempted && !token()) {
                retainedFeasibilityBackoff.recordDeclined()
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
        // When maximizing an auxiliary strict-feasibility margin yields zero in float, certify the dual bound
        // directly from this float solve instead of certifying a zero-margin primal and re-solving.
        val floatRes = attempt.second
        val escalatedMarginBound = strictMarginColumn >= 0 && claim == LpClaim.FEASIBLE_COMPLETION &&
            floatRes != null && floatRes.optimal &&
            strictMarginColumn < floatRes.primal.size &&
            floatRes.primal[strictMarginColumn] <= lpIntegralityTolerance(context.feasibilityTolerance)
        val effectiveClaim = if (escalatedMarginBound) LpClaim.BOUND else claim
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
            continuationLimits = continuationLimits.fundedFor(certWork, cache = continuationCache),
            fullContinuation = fullContinuation,
            observer = proofObserver,
            sparsePointRecovery = sparsePointRecovery,
            claim = effectiveClaim,
            refinement = refinementRequest(refinementLimits ?: context.refinementLimits(certWork)),
            reconstructionLimits = context.reconstructionLimits(working, certWork),
            basisLimits = context.basisLimits.fundedFor(certWork),
            boundTarget = if (escalatedMarginBound) boundTarget ?: BigFraction.ZERO else boundTarget,
            allowBoundReconstruction = allowBoundReconstruction,
            tuning = context.tuning,
            strictEndpointBasisBackoff = strictEndpointBasisBackoff,
        )
        observation?.finish(certified, certified.certificationReused)
        if (token()) return null
        lastResult = certified
        return certified
    }

    // Partial search nodes only certify cheap float contradictions or zero-margin bounds; feasible
    // float solutions and uncertified conflicts defer refinement and exact continuation to full checks.
    @Suppress("TooGenericExceptionCaught")
    fun solvePartialConflict(
        token: ExecutionControl = cancellation,
        strictMarginColumn: Int = -1,
        observer: LpCertificationObserver? = null,
        allowBoundReconstruction: Boolean = true,
    ): CertifiedLpResult? {
        requireAvailable()
        if (closed || token()) {
            lastMetrics = LpSolveMetrics()
            return null
        }
        if (state.conflict != null) discardFloatProgress()
        certifyBoundConflict(state, token, context.certificationPolicy, observer, LpClaim.CONTRADICTION)?.let {
            if (token()) return null
            lastPartial = null
            return settledWithoutFloat(it)
        }
        reusedPartialResult(strictMarginColumn, allowBoundReconstruction)?.let { return settledWithoutFloat(it) }
        val float = LpPhaseTimer(observer.takeUnless { context.numericalDeductions }, LpSolvePhase.SCOPED_FLOAT)
        val attempt = solveFloat(null, token)
        lastFloatTermination?.let { float.finish(it.name, lastMetrics.workOps, lastMetrics.pivots) }
        if (attempt == null) {
            lastPartial = null
            return null
        }
        val floatRes = attempt.second
        val deferWithoutCertification = if (floatRes != null) {
            !floatRes.optimal || strictMarginColumn < 0 ||
                (strictMarginColumn < floatRes.primal.size &&
                    floatRes.primal[strictMarginColumn] > lpIntegralityTolerance(context.feasibilityTolerance))
        } else {
            attempt.first.infeasibleRay == null && attempt.first.infeasibleBasis == null
        }
        if (deferWithoutCertification) {
            val quick = CertifiedLpResult(floatRes, null, null, null, null, false, { null })
            rememberPartialResult(state.model, strictMarginColumn, quick, allowBoundReconstruction = true)
            lastResult = quick
            return quick
        }
        val claim = if (floatRes != null) LpClaim.BOUND else LpClaim.CONTRADICTION
        if (claim == LpClaim.BOUND && floatRes != null &&
            (!allowBoundReconstruction || partialBoundDimensionDeclined())
        ) {
            return solveDirectPartialBound(attempt.first, floatRes, strictMarginColumn, observer, token)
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
            counterResults = checkedResults,
            continuationCache = continuationCache,
            observer = observer,
            sparsePointRecovery = false,
            claim = claim,
            refinement = null,
            reconstructionLimits = limits,
            basisLimits = context.basisLimits.fundedFor(certWork),
            boundTarget = BigFraction.ZERO,
            tuning = context.tuning,
            strictEndpointBasisBackoff = strictEndpointBasisBackoff,
            allowContinuation = false,
        )
        if (token()) {
            lastPartial = null
            return null
        }
        if (claim == LpClaim.BOUND && certified.bound == null &&
            certified.reconstruction?.decline == ReconstructionDecline.DIMENSION
        ) {
            partialBoundDimensionDeclinedRevision = state.matrixRevision
            partialBoundDimensionDeclinedCoords = limits.maxCoordinates
            partialBoundDimensionDeclinedEntries = limits.maxEntries
        }
        rememberPartialResult(state.model, strictMarginColumn, certified, allowBoundReconstruction = true)
        lastResult = certified
        return certified
    }

    private fun settledWithoutFloat(result: CertifiedLpResult): CertifiedLpResult {
        lastResult = result
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        return result
    }

    private fun refinementRequest(limits: LpRefinementLimits): LpRefinementRequest = LpRefinementRequest(
        this, refinementCache, limits, workLimit, iterationLimit, preparationWork, lastMetrics,
    )

    private fun reusedPartialResult(strictMarginColumn: Int, allowBoundReconstruction: Boolean): CertifiedLpResult? {
        val last = lastPartial ?: return null
        if (pendingFloat != null || state.conflict != null || last.model !== state.model ||
            last.strictMarginColumn != strictMarginColumn ||
            (allowBoundReconstruction && !last.allowBoundReconstruction)
        ) {
            return null
        }
        return last.result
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
        observer: LpCertificationObserver?,
        token: ExecutionControl,
    ): CertifiedLpResult? {
        val working = requireNotNull(state.ownerWorkingModel())
        val direct = if (failedDirectDual?.failsAgain(state, floatRes.duals) == true) {
            null
        } else {
            var missingColumn = -1
            var missingUpper = false
            var missingMultipliers: List<BigFraction>? = null
            val checked = certifyLpBound(
                working, floatRes.duals, observer, context.certificationPolicy, token, context.tuning,
            ) { column, upper, multipliers ->
                missingColumn = column
                missingUpper = upper
                missingMultipliers = multipliers
            } ?: (solver as? ComponentLpSolverCapability)?.exactBound(observer, context.certificationPolicy)
            val multipliers = missingMultipliers
            if (checked == null && missingColumn >= 0 && multipliers != null && !token()) {
                failedDirectDual = FailedDirectDual(state, floatRes.duals, missingColumn, missingUpper, multipliers)
            }
            checked
        }
        if (token()) {
            lastPartial = null
            return null
        }
        val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
        val skipTarget = (direct != null && direct.value >= BigFraction.ZERO) ||
            failedTargetDual?.failsAgain(state, floatRes.duals, BigFraction.ZERO) == true
        val bound = if (skipTarget) {
            direct
        } else {
            certifyLpBoundAtTarget(
                working, floatRes, direct, BigFraction.ZERO,
                context.reconstructionLimits(working, certWork), token, observer,
                context.certificationPolicy, context.tuning,
            ) { missingColumn, missingUpper, multipliers ->
                failedTargetDual = FailedTargetDual(
                    state, floatRes.duals, BigFraction.ZERO, missingColumn, missingUpper, multipliers,
                )
            }
        }
        if (token()) {
            lastPartial = null
            return null
        }
        val certified = CertifiedLpResult(floatRes, bound, null, null, null, working.hasIntegralObjective(), { null })
        if (bound != null) {
            checkedResults.remember(working, certified, context.certificationPolicy)
        }
        rememberPartialResult(state.model, strictMarginColumn, certified, allowBoundReconstruction = false)
        lastResult = certified
        return certified
    }

    private fun rememberPartialResult(
        model: ExactLpModel,
        strictMarginColumn: Int,
        result: CertifiedLpResult,
        allowBoundReconstruction: Boolean,
    ) {
        val refuting = result.verdict == LpVerdict.INFEASIBLE ||
            (strictMarginColumn >= 0 && result.lowerBound?.let { it >= BigFraction.ZERO } == true)
        val reusable = context.certificationPolicy === ProductionLpCertificationPolicy &&
            result.float?.optimal == true && !refuting
        lastPartial = if (reusable) {
            PartialResult(model, strictMarginColumn, allowBoundReconstruction, result)
        } else {
            null
        }
    }

    private class RetainedFeasibilityAttempt(val attempted: Boolean, val result: CertifiedLpResult?)

    private fun tryRetainedFeasibility(
        token: ExecutionControl,
        limits: ExactContinuationLimits,
        fullEffort: Boolean,
        observer: LpCertificationObserver?,
        claim: LpClaim,
    ): RetainedFeasibilityAttempt {
        val current = state
        val remaining = continuationCache.remaining(limits)
        val allowance = token.admission?.quotaRemaining?.coerceAtLeast(0L) ?: Long.MAX_VALUE
        val offered = limits.copy(
            maxWork = saturatedAdd(continuationCache.usedWork, minOf(remaining.maxWork, allowance) / 4L),
            maxAllocation = saturatedAdd(continuationCache.usedAllocation, remaining.maxAllocation / 4L),
        )
        val continued = continueRetainedExactLp(
            current,
            continuationCache,
            token,
            offered,
            fullEffort,
            allowStrict = true,
        ) ?: return RetainedFeasibilityAttempt(attempted = false, result = null)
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
        if (!accepted) return RetainedFeasibilityAttempt(attempted = true, result = null)
        return RetainedFeasibilityAttempt(
            attempted = true,
            result = CertifiedLpResult(
                null, null, witness, null, conflict, false, { null },
                conflictSupport = continued.support.takeIf { conflict != null },
                continuation = continued.metrics,
            ),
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

    fun numericalDirectionalBounds(
        point: LpModel, column: Int, split: Long, allowance: Long, minimumGain: Double?,
        token: ExecutionControl, directions: LpProbeDirections, retainDeductions: Boolean,
        observe: (LpProbeMetrics) -> Unit,
    ): LpNumericalDirectionalBounds? {
        val current = solver as? LpDirectionalBoundSolver ?: return null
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

    // Pure binary64 Farkas certificate from the last infeasible float solve, without exact elimination
    // or re-checking. Null when the binary64 ray cannot establish its premises against the live box.
    fun floatFarkasCertificate(token: ExecutionControl = cancellation): FloatFarkasCertificate? {
        requireAvailable()
        val ray = solver?.infeasibleRay ?: return null
        val model = state.ownerWorkingModel() ?: return null
        return FloatFarkasCertificate.of(model, ray, token, context.feasibilityTolerance)
    }

    fun discardRetainedBasis() {
        if (!closed && pendingFloat == null) solver?.discardRetainedBasis()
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
        if (!prepare(token)) return null
        val current = requireNotNull(solver)
        var solveStarted = false
        val result = try {
            runFinally({ recordPendingAppendSolve(current) }) {
                runFinally({ if (solveStarted) lastMetrics = current.lastMetrics }) {
                    if (!adoptPrepared(current, state, token)) return null
                    solveStarted = true
                    val queryAllowance = allowance ?: if (current is ComponentLpSolver) {
                        LpFloatAllowance(workLimit, iterationLimit)
                    } else null
                    observeFloatQuery(current, queryAllowance, token)
                    when {
                        warm == null || current is ComponentLpSolver -> current.resolveBounds(queryAllowance)
                        allowance != null && current is PersistentLpSolver ->
                            current.withFloatAllowance(allowance) { current.solve(warm) }
                        else -> current.solve(warm)
                    }.also {
                        lastFloatTermination = current.lastTermination
                    }
                }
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
        allowance: LpFloatAllowance?,
        token: ExecutionControl = cancellation,
        retainFundingStop: Boolean = false,
        warm: Basis? = null,
        shouldPause: () -> Boolean = { false },
    ): Pair<LpSolver, FloatLpResult?>? {
        requireAvailable()
        require(quantum >= 0L && (allowance == null || !retainFundingStop || allowance.work > 0L))
        floatInvocation = token
        lastResult = null
        lastMetrics = LpSolveMetrics()
        lastFloatTermination = null
        if (closed || token() || cancellation()) {
            discardFloatProgress()
            return null
        }
        if (retainFundingStop && allowance != null) {
            if (workLimit > 0L) workLimit = maxOf(workLimit, allowance.work)
            if (iterationLimit > 0) iterationLimit = maxOf(iterationLimit, allowance.iterations)
        }
        if (!prepare(token)) {
            discardFloatProgress()
            return null
        }
        val current = requireNotNull(solver)
        if (current !is ResumableLpSolver) {
            val active = token.includingStop(ExecutionControl { shouldPause() })
            val limit = allowance?.let {
                if (quantum > 0L) {
                    it.copy(work = if (it.work > 0L) minOf(quantum, it.work) else quantum)
                } else it
            }
            return solveFloatQuery(warm = warm, token = active, allowance = limit)
        }
        var pending = pendingFloat
        if (retainFundingStop && allowance != null && pending != null && pending.allowance != allowance) {
            if (!current.promoteSolve(allowance)) {
                discardFloatProgress()
                return advanceFloat(quantum, allowance, token, retainFundingStop, warm, shouldPause)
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
            observeFloatQuery(current, allowance, token)
            pending = PendingFloat(current.openSolve(allowance, retainFundingStop, warm), allowance)
            pendingFloat = pending
        }
        try {
            val step = pending.cursor.advance(quantum, shouldPause)
            val actual = current.lastMetrics
            lastMetrics = actual - pending.reported
            pending.reported = actual
            if (step is WorkStep.Paused) {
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
            return current to (step as WorkStep.Completed<FloatLpResult?>).value
        } catch (primary: Throwable) {
            primary.suppressing { discardFloatProgress() }
            throw primary
        }
    }

    private fun observeFloatQuery(
        current: RetainedLpSolver,
        allowance: LpFloatAllowance?,
        token: ExecutionControl,
    ) {
        val observer = context.onQuery ?: return
        val model = state.ownerWorkingModel(LpProjectionMeter(cancellation = token)) ?: return
        val query = LpQueryObservation(
            model,
            allowance?.work ?: workLimit,
            if (current is ComponentLpSolverCapability) componentPricing() else pricing,
            if (componentAdmission == null) componentSplit else current is ComponentLpSolverCapability,
        )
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
        runFinally({ if (current != null) closeOwner(current) }) {
            pending.cursor.close()
            if (current != null) recordPendingAppendSolve(current)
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
        lastPartial = null
        failedDirectDual = null
        failedTargetDual = null
        require(working.source === state) { "working model belongs to another source state" }
        require(allowance == null || (allowance.work > 0L && allowance.iterations >= 0))
        val childWork = allowance?.work?.let { if (workLimit > 0L) minOf(it, workLimit) else it } ?: workLimit
        val childIterations = allowance?.iterations?.takeIf { it > 0 }?.let {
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
        return runFinally({
            try {
                scope.close()
            } finally {
                lastWorkingMetrics = scope.metrics
                lastResult = null
                workingActive = false
            }
        }) { block(scope) }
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
        return install(replacement.first, next) {
            if (token()) return@install false
            retirePendingAppendSolve()
            true
        }
    }

    // Publishes `next` under its new numerical owner, which is closed unless `admit` accepts it.
    private inline fun install(replacement: RetainedLpSolver, next: LpBoundTrail, admit: () -> Boolean): Boolean {
        var published = false
        return runFinally({ if (!published) closeOwner(replacement) }) {
            if (!admit()) return false
            val old = solver
            solver = replacement
            publish(next)
            published = true
            if (old != null) closeOwner(old)
            true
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
            runFinally({ closeOwner(staging.first) }) {
                staging.second.basicVars.map { compaction.column(it) }.filter { it >= 0 }.toIntArray()
            }
        } else {
            IntArray(next.state.model.m) { next.state.model.n + it }
        }
        val prepareComponents = componentSplit && solver == null && compaction == null
        val replacement = prepared(next.state, token, append, warm, replacementWorkLimit, ordinaryWorkLimit,
            allowComponents = prepareComponents) ?: return false
        return install(replacement.first, next) {
            val replacementWork = if (append) appendBasisLifecycleWork(replacement.first) else null
            if (append) recordAppendWork(replacementWork)
            if ((warm == null && !replacement.second.basicVars.contentEquals(expected)) || token()) {
                return@install false
            }
            if (append) {
                pendingAppendSolveWork = basisWorkUnits(replacementWork)
                pendingAppendSolveWorkComplete = basisWorkComplete(replacementWork)
                pendingAppendSolve = true
                pendingAppendSolveOwner = replacement.first
            } else {
                retirePendingAppendSolve()
            }
            true
        }
    }

    private fun appendComponentRows(
        next: LpExactState,
        components: ComponentLpSolver,
        token: ExecutionControl,
        workBudget: Long,
    ): Boolean = try {
        val factory = context.tunedEngineFactory
        val adoptScalars = (factory as? LpScalarAdoptionFactory)?.let { it::prepareScalarAdoption }
        val fork = (factory as? LpScalarForkFactory)?.takeIf { adoptScalars == null }
        components.appendLocalRows(next, token, workBudget, componentAdmission, fork = fork?.let { copying ->
            { source, previous, model, warm, childToken, staging ->
                copying.newScalarFork(source, previous, model, warm, childToken, staging,
                    componentPricing(model, next.model.n, components.rowOnlyRows))
            }
        }, adoptScalars = adoptScalars) { part, childToken, childWork ->
            newPersistentLpSolver(part, childToken, refactorUpdateLimit, iterationLimit,
                childWork, trackDegeneracy, factory,
                componentPricing(part, next.model.n, components.rowOnlyRows), context.feasibilityTolerance,
                numericalDeductions = context.numericalDeductions).also { it.deferUnscaledSourceDiagnostics() }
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

    private fun retirePendingAppendSolve() {
        solver?.let { recordPendingAppendSolve(it) }
        clearPendingAppendSolve()
    }

    private fun clearPendingAppendSolve() {
        pendingAppendSolve = false
        pendingAppendSolveOwner = null
        pendingAppendSolveWork = null
        pendingAppendSolveWorkComplete = false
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
                                remaining, trackDegeneracy, context.tunedEngineFactory,
                                componentPricing(part, working.n, rowOnlyRows), context.feasibilityTolerance,
                                numericalDeductions = context.numericalDeductions)
                                .also { it.deferUnscaledSourceDiagnostics() }
                        },
                        { parent, parts, solvers, isolated ->
                            ComponentLpSolver(
                                parent, parts, solvers, isolated, context.numericalDeductions,
                                context.feasibilityTolerance, context.tuning,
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
                        maxUnadmittedOwners = context.tuning.maxUnadmittedComponentOwners,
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
                    context.tunedEngineFactory,
                    pricing,
                    context.feasibilityTolerance,
                    numericalDeductions = context.numericalDeductions,
                ).also { it.deferUnscaledSourceDiagnostics() }
            }
            createdOwners++
            peakOwners = maxOf(peakOwners, createdOwners - closedOwners)
            if (!candidate.adopt(next, token)) return null
            val basis = runFinally(last = {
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

    private fun closeRejectedCandidate(candidate: RetainedLpSolver, recordWork: Boolean, primary: Throwable?) {
        runFinally({ closeOwner(candidate, primary) }) {
            if (recordWork) primary.suppressing { recordAppendWork(appendBasisLifecycleWork(candidate)) }
        }
    }

    private fun closeOwner(owner: RetainedLpSolver, primary: Throwable? = null) {
        try {
            primary.suppressing { owner.close() }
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
        retainedBackoffTableau = null
        retainedFeasibilityBackoff.reset()
        strictEndpointBasisBackoff.reset()
        checkedResults.declineStorage()
        lastPartial = null
        failedDirectDual = null
        failedTargetDual = null
        lastResult = null
        val current = solver
        solver = null
        if (current != null) closeOwner(current)
    }
}
