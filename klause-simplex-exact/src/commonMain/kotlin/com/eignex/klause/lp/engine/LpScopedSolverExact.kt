package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runFinally
import com.eignex.util.collections.IntArrayList
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.math.abs

private class ScopedPartialResult(
    val model: ExactLpModel,
    val strictMarginColumn: Int,
    val allowBoundReconstruction: Boolean,
    val result: CertifiedLpResult,
)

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

private class LpScopedExactState(tuning: LpEngineTuning) : LpScopedExactAttachment {
    val continuationCache = LpExactContinuationCache()
    val retainedFeasibilityBackoff = ExponentialAttemptBackoff(
        tuning.retainedFeasibilityBackoffThreshold,
        tuning.retainedFeasibilityBackoffInitial,
        tuning.retainedFeasibilityBackoffMax,
    )
    var retainedBackoffTableau: Any? = null
    val strictEndpointBasisBackoff = ExponentialAttemptBackoff(
        tuning.strictEndpointBasisBackoffThreshold,
        tuning.strictEndpointBasisBackoffInitial,
        tuning.strictEndpointBasisBackoffMax,
    )
    val checkedResults = LpCounterResults()
    val refinementCache = LpRefinementCache()
    val pointRecoveryCache = LpRefinementCache()
    var lastPartial: ScopedPartialResult? = null
    var partialBoundDimensionDeclinedRevision: Long = -1L
    var partialBoundDimensionDeclinedCoords: Int = -1
    var partialBoundDimensionDeclinedEntries: Int = -1
    var failedDirectDual: FailedDirectDual? = null
    var failedTargetDual: FailedTargetDual? = null
    var lastResult: CertifiedLpResult? = null
    var lastWorkingMetrics: LpWorkingMetrics? = null

    override fun onClearResult() {
        lastResult = null
    }

    override fun onClose() {
        continuationCache.clear()
        retainedBackoffTableau = null
        retainedFeasibilityBackoff.reset()
        strictEndpointBasisBackoff.reset()
        checkedResults.declineStorage()
        lastPartial = null
        failedDirectDual = null
        failedTargetDual = null
        lastResult = null
    }
}

private fun LpScopedSolver.exactState(): LpScopedExactState {
    val existing = exactAttachment as? LpScopedExactState
    if (existing != null) return existing
    return LpScopedExactState(context.tuning).also { created ->
        if (closed) created.onClose()
        exactAttachment = created
    }
}

private fun LpScopedSolver.exactContext(): LpSolveContext = when (val ctx = context) {
    is LpSolveContext -> ctx
    LpFloatSolveContext.Production -> LpSolveContext.Production
    else -> LpSolveContext(
        engineFactory = ctx.engineFactory,
        onQuery = ctx.onQuery,
        numericalDeductions = ctx.numericalDeductions,
        feasibilityTolerance = ctx.feasibilityTolerance,
        tuning = ctx.tuning,
    )
}

@InternalKlauseApi
val LpScopedSolver.proofPolicy: LpCertificationPolicy get() = exactContext().certificationPolicy

@InternalKlauseApi
val LpScopedSolver.continuationLimits: ExactContinuationLimits get() = exactContext().continuationLimits

@InternalKlauseApi
val LpScopedSolver.refinementCache: LpRefinementCache get() = exactState().refinementCache

@InternalKlauseApi
val LpScopedSolver.pointRecoveryCache: LpRefinementCache get() = exactState().pointRecoveryCache

@InternalKlauseApi
val LpScopedSolver.checkedResultStorageDeclined: Boolean
    get() = (exactAttachment as? LpScopedExactState)?.checkedResults?.storageDeclined ?: closed

@InternalKlauseApi
val LpScopedSolver.lastResult: CertifiedLpResult?
    get() = (exactAttachment as? LpScopedExactState)?.lastResult

@InternalKlauseApi
val LpScopedSolver.lastWorkingMetrics: LpWorkingMetrics?
    get() = (exactAttachment as? LpScopedExactState)?.lastWorkingMetrics

@InternalKlauseApi
fun LpScopedSolver.restrictPreparation(grant: LpCertificationGrant) =
    restrictPreparation(grant.work, grant.allocation)

@InternalKlauseApi
fun <T> LpScopedSolver.withinPreparation(grant: LpCertificationGrant, block: () -> T): T =
    withinPreparation(grant.work, grant.allocation, block)

@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
fun LpScopedSolver.solve(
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
    val exact = exactState()
    val ctx = exactContext()
    if (state.conflict != null) discardFloatProgress()
    certifyBoundConflict(state, token, ctx.certificationPolicy, observer, claim)?.let {
        return if (token()) null else settledWithoutFloat(exact, it)
    }
    val activeContinuation = exact.continuationCache.continuation
    if (activeContinuation !== exact.retainedBackoffTableau) {
        exact.retainedBackoffTableau = activeContinuation
        exact.retainedFeasibilityBackoff.reset()
    }
    val retainedEligible = warm == null && !floatPaused && !ctx.numericalDeductions &&
        ctx.certificationPolicy === ProductionLpCertificationPolicy &&
        (claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION) &&
        activeContinuation?.canRebind == true
    val tryRetained = retainedEligible && exact.retainedFeasibilityBackoff.shouldAttempt()
    if (retainedEligible && !tryRetained) exact.retainedFeasibilityBackoff.recordSkipped()
    val observation = observer?.takeIf { tryRetained && it !is LpClaimObservation }
        ?.let { LpClaimObservation(claim, it) }
    val proofObserver = observation ?: observer
    if (tryRetained) {
        val current = state
        val attempt = tryRetainedFeasibility(exact, token, continuationLimits, fullContinuation, proofObserver, claim)
        val retained = attempt.result
        if (retained != null) {
            val marginOk = strictMarginColumn < 0 ||
                retained.verdict == LpVerdict.INFEASIBLE ||
                retained.exactPrimal?.getOrNull(strictMarginColumn)?.signum() == 1
            if (marginOk) {
                exact.retainedFeasibilityBackoff.recordAccepted()
                observation?.finish(retained)
                return if (token() || state !== current) null else settledWithoutFloat(exact, retained)
            }
            if (!token()) exact.retainedFeasibilityBackoff.recordDeclined()
        } else if (attempt.attempted && !token()) {
            exact.retainedFeasibilityBackoff.recordDeclined()
        }
        if (token()) {
            observation?.finish("CANCELLED")
            return null
        }
    }
    val float = LpPhaseTimer(observer.takeUnless { ctx.numericalDeductions }, LpSolvePhase.SCOPED_FLOAT)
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
        floatRes.primal[strictMarginColumn] <= lpIntegralityTolerance(ctx.feasibilityTolerance)
    val effectiveClaim = if (escalatedMarginBound) LpClaim.BOUND else claim
    val working = requireNotNull(state.ownerWorkingModel())
    val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
    val certified = certifyLpResult(
        working,
        attempt.first,
        attempt.second,
        token,
        policy = ctx.certificationPolicy,
        counterResults = counterResults ?: exact.checkedResults,
        continuationCache = exact.continuationCache,
        continuationLimits = continuationLimits.fundedFor(certWork, cache = exact.continuationCache),
        fullContinuation = fullContinuation,
        observer = proofObserver,
        sparsePointRecovery = sparsePointRecovery,
        claim = effectiveClaim,
        refinement = refinementRequest(exact, refinementLimits ?: ctx.refinementLimits(certWork)),
        reconstructionLimits = ctx.reconstructionLimits(working, certWork),
        basisLimits = ctx.basisLimits.fundedFor(certWork),
        boundTarget = if (escalatedMarginBound) boundTarget ?: BigFraction.ZERO else boundTarget,
        allowBoundReconstruction = allowBoundReconstruction,
        tuning = ctx.tuning,
        strictEndpointBasisBackoff = exact.strictEndpointBasisBackoff,
    )
    observation?.finish(certified, certified.certificationReused)
    if (token()) return null
    exact.lastResult = certified
    return certified
}

// Partial search nodes only certify cheap float contradictions or zero-margin bounds; feasible
// float solutions and uncertified conflicts defer refinement and exact continuation to full checks.
@Suppress("TooGenericExceptionCaught")
@InternalKlauseApi
fun LpScopedSolver.solvePartialConflict(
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
    val exact = exactState()
    val ctx = exactContext()
    if (state.conflict != null) discardFloatProgress()
    certifyBoundConflict(state, token, ctx.certificationPolicy, observer, LpClaim.CONTRADICTION)?.let {
        if (token()) return null
        exact.lastPartial = null
        return settledWithoutFloat(exact, it)
    }
    reusedPartialResult(exact, strictMarginColumn, allowBoundReconstruction)?.let {
        return settledWithoutFloat(exact, it)
    }
    val float = LpPhaseTimer(observer.takeUnless { ctx.numericalDeductions }, LpSolvePhase.SCOPED_FLOAT)
    val attempt = solveFloat(null, token)
    lastFloatTermination?.let { float.finish(it.name, lastMetrics.workOps, lastMetrics.pivots) }
    if (attempt == null) {
        exact.lastPartial = null
        return null
    }
    val floatRes = attempt.second
    val deferWithoutCertification = if (floatRes != null) {
        !floatRes.optimal || strictMarginColumn < 0 ||
            (strictMarginColumn < floatRes.primal.size &&
                floatRes.primal[strictMarginColumn] > lpIntegralityTolerance(ctx.feasibilityTolerance))
    } else {
        attempt.first.infeasibleRay == null && attempt.first.infeasibleBasis == null
    }
    if (deferWithoutCertification) {
        val quick = CertifiedLpResult(floatRes, null, null, null, null, false, { null })
        rememberPartialResult(exact, ctx, state.model, strictMarginColumn, quick, allowBoundReconstruction = true)
        exact.lastResult = quick
        return quick
    }
    val claim = if (floatRes != null) LpClaim.BOUND else LpClaim.CONTRADICTION
    if (claim == LpClaim.BOUND && floatRes != null &&
        (!allowBoundReconstruction || partialBoundDimensionDeclined(exact, ctx))
    ) {
        return solveDirectPartialBound(exact, ctx, attempt.first, floatRes, strictMarginColumn, observer, token)
    }
    val working = requireNotNull(state.ownerWorkingModel())
    val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
    val limits = ctx.reconstructionLimits(working, certWork)
    val certified = certifyLpResult(
        working,
        attempt.first,
        floatRes,
        token,
        policy = ctx.certificationPolicy,
        counterResults = exact.checkedResults,
        continuationCache = exact.continuationCache,
        observer = observer,
        sparsePointRecovery = false,
        claim = claim,
        refinement = null,
        reconstructionLimits = limits,
        basisLimits = ctx.basisLimits.fundedFor(certWork),
        boundTarget = BigFraction.ZERO,
        tuning = ctx.tuning,
        strictEndpointBasisBackoff = exact.strictEndpointBasisBackoff,
        allowContinuation = false,
    )
    if (token()) {
        exact.lastPartial = null
        return null
    }
    if (claim == LpClaim.BOUND && certified.bound == null &&
        certified.reconstruction?.decline == ReconstructionDecline.DIMENSION
    ) {
        exact.partialBoundDimensionDeclinedRevision = state.matrixRevision
        exact.partialBoundDimensionDeclinedCoords = limits.maxCoordinates
        exact.partialBoundDimensionDeclinedEntries = limits.maxEntries
    }
    rememberPartialResult(exact, ctx, state.model, strictMarginColumn, certified, allowBoundReconstruction = true)
    exact.lastResult = certified
    return certified
}

@InternalKlauseApi
fun <T> LpScopedSolver.withWorkingModel(
    working: LpWorkingModel,
    token: ExecutionControl = cancellation,
    allowance: LpFloatAllowance? = null,
    block: (LpWorkingScope) -> T,
): T {
    requireAvailable()
    check(!closed) { "scoped solver is closed" }
    discardFloatProgress()
    val exact = exactState()
    exact.lastPartial = null
    exact.failedDirectDual = null
    exact.failedTargetDual = null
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
        trackDegeneracy, maxRetainedRows, pricing, childSplit,
        componentAdmission.takeIf { childSplit }, childMonolithicPreparationWork, solveWorkLimit,
    )
    val scope = LpWorkingScope(working, child, scopeToken)
    workingActive = true
    exact.lastResult = null
    exact.lastWorkingMetrics = null
    return runFinally({
        try {
            scope.close()
        } finally {
            exact.lastWorkingMetrics = scope.metrics
            exact.lastResult = null
            workingActive = false
        }
    }) { block(scope) }
}

private fun LpScopedSolver.settledWithoutFloat(
    exact: LpScopedExactState,
    result: CertifiedLpResult,
): CertifiedLpResult {
    exact.lastResult = result
    lastMetrics = LpSolveMetrics()
    lastFloatTermination = null
    return result
}

private fun LpScopedSolver.refinementRequest(
    exact: LpScopedExactState,
    limits: LpRefinementLimits,
): LpRefinementRequest = LpRefinementRequest(
    this, exact.refinementCache, limits, workLimit, iterationLimit, preparationWork, lastMetrics,
)

private fun LpScopedSolver.reusedPartialResult(
    exact: LpScopedExactState,
    strictMarginColumn: Int,
    allowBoundReconstruction: Boolean,
): CertifiedLpResult? {
    val last = exact.lastPartial ?: return null
    if (floatPaused || state.conflict != null || last.model !== state.model ||
        last.strictMarginColumn != strictMarginColumn ||
        (allowBoundReconstruction && !last.allowBoundReconstruction)
    ) {
        return null
    }
    return last.result
}

private fun LpScopedSolver.partialBoundDimensionDeclined(
    exact: LpScopedExactState,
    ctx: LpSolveContext,
): Boolean {
    val explicit = ctx.reconstructionLimits ?: return false
    return ctx.certificationPolicy === ProductionLpCertificationPolicy &&
        state.matrixRevision == exact.partialBoundDimensionDeclinedRevision &&
        explicit.maxCoordinates <= exact.partialBoundDimensionDeclinedCoords &&
        explicit.maxEntries <= exact.partialBoundDimensionDeclinedEntries
}

@Suppress("LongParameterList")
private fun LpScopedSolver.solveDirectPartialBound(
    exact: LpScopedExactState,
    ctx: LpSolveContext,
    solver: LpSolver,
    floatRes: FloatLpResult,
    strictMarginColumn: Int,
    observer: LpCertificationObserver?,
    token: ExecutionControl,
): CertifiedLpResult? {
    val working = requireNotNull(state.ownerWorkingModel())
    val direct = if (exact.failedDirectDual?.failsAgain(state, floatRes.duals) == true) {
        null
    } else {
        var missingColumn = -1
        var missingUpper = false
        var missingMultipliers: List<BigFraction>? = null
        val checked = certifyLpBound(
            working, floatRes.duals, observer, ctx.certificationPolicy, token, ctx.tuning,
        ) { column, upper, multipliers ->
            missingColumn = column
            missingUpper = upper
            missingMultipliers = multipliers
        } ?: (solver as? ComponentLpSolverCapability)?.exactBound(observer, ctx.certificationPolicy)
        val multipliers = missingMultipliers
        if (checked == null && missingColumn >= 0 && multipliers != null && !token()) {
            exact.failedDirectDual = FailedDirectDual(state, floatRes.duals, missingColumn, missingUpper, multipliers)
        }
        checked
    }
    if (token()) {
        exact.lastPartial = null
        return null
    }
    val certWork = solveCertificationWork(workLimit, lastMetrics.workOps, token)
    val skipTarget = (direct != null && direct.value >= BigFraction.ZERO) ||
        exact.failedTargetDual?.failsAgain(state, floatRes.duals, BigFraction.ZERO) == true
    val bound = if (skipTarget) {
        direct
    } else {
        certifyLpBoundAtTarget(
            working, floatRes, direct, BigFraction.ZERO,
            ctx.reconstructionLimits(working, certWork), token, observer,
            ctx.certificationPolicy, ctx.tuning,
        ) { missingColumn, missingUpper, multipliers ->
            exact.failedTargetDual = FailedTargetDual(
                state, floatRes.duals, BigFraction.ZERO, missingColumn, missingUpper, multipliers,
            )
        }
    }
    if (token()) {
        exact.lastPartial = null
        return null
    }
    val certified = CertifiedLpResult(floatRes, bound, null, null, null, working.hasIntegralObjective(), { null })
    if (bound != null) {
        exact.checkedResults.remember(working, certified, ctx.certificationPolicy)
    }
    rememberPartialResult(exact, ctx, state.model, strictMarginColumn, certified, allowBoundReconstruction = false)
    exact.lastResult = certified
    return certified
}

@Suppress("LongParameterList")
private fun rememberPartialResult(
    exact: LpScopedExactState,
    ctx: LpSolveContext,
    model: ExactLpModel,
    strictMarginColumn: Int,
    result: CertifiedLpResult,
    allowBoundReconstruction: Boolean,
) {
    val refuting = result.verdict == LpVerdict.INFEASIBLE ||
        (strictMarginColumn >= 0 && result.lowerBound?.let { it >= BigFraction.ZERO } == true)
    val reusable = ctx.certificationPolicy === ProductionLpCertificationPolicy &&
        result.float?.optimal == true && !refuting
    exact.lastPartial = if (reusable) {
        ScopedPartialResult(model, strictMarginColumn, allowBoundReconstruction, result)
    } else {
        null
    }
}

private class RetainedFeasibilityAttempt(val attempted: Boolean, val result: CertifiedLpResult?)

@Suppress("LongParameterList")
private fun LpScopedSolver.tryRetainedFeasibility(
    exact: LpScopedExactState,
    token: ExecutionControl,
    limits: ExactContinuationLimits,
    fullEffort: Boolean,
    observer: LpCertificationObserver?,
    claim: LpClaim,
): RetainedFeasibilityAttempt {
    val current = state
    val remaining = exact.continuationCache.remaining(limits)
    val allowance = token.admission?.quotaRemaining?.coerceAtLeast(0L) ?: Long.MAX_VALUE
    val offered = limits.copy(
        maxWork = saturatedAdd(exact.continuationCache.usedWork, minOf(remaining.maxWork, allowance) / 4L),
        maxAllocation = saturatedAdd(exact.continuationCache.usedAllocation, remaining.maxAllocation / 4L),
    )
    val continued = continueRetainedExactLp(
        current,
        exact.continuationCache,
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
