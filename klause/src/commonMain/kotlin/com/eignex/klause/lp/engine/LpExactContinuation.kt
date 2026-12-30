package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ContinuationBudget
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ContinuationPhase
import com.eignex.klause.simplex.exact.ContinuationStatus
import com.eignex.klause.simplex.exact.ContinuationStop
import com.eignex.klause.simplex.exact.ExactContinuation
import com.eignex.klause.simplex.exact.ExactContinuationBoundUpdate
import com.eignex.klause.simplex.exact.ExactContinuationInput
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.workScheduled
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.saturatedAdd
import kotlin.time.Duration.Companion.nanoseconds
import kotlin.time.TimeSource

internal class LpExactContinuationCache {
    internal var state: LpExactState? = null
    internal var key: ByteArray? = null
    internal var headings: List<Int>? = null
    internal var statuses: List<VarStatus>? = null
    internal var allowStrict: Boolean = false
    internal var continuation: ExactContinuation? = null
    private var inputWork = 0L
    private var inputAllocation = 0L
    private var inputTimeNs = 0L
    val usedWork get() = continuation?.usedWork ?: inputWork
    val usedAllocation get() = continuation?.usedAllocation ?: inputAllocation
    val usedTimeNs get() = continuation?.usedTimeNs ?: inputTimeNs
    val scalarPeak get() = continuation?.normalizedScalarPeak ?: 0

    fun remaining(limits: ExactContinuationLimits) = limits.copy(
        maxWork = (limits.maxWork - usedWork).coerceAtLeast(0),
        maxAllocation = (limits.maxAllocation - usedAllocation).coerceAtLeast(0),
        maxTimeNs = limits.maxTimeNs?.let { (it - usedTimeNs).coerceAtLeast(0) },
    )

    fun accountInput(work: Long, allocation: Long, timeNs: Long) {
        require(work >= 0L && allocation >= 0L && timeNs >= 0L)
        continuation?.let {
            it.account(work, allocation, timeNs)
            return
        }
        inputWork = saturatedAdd(inputWork, work)
        inputAllocation = saturatedAdd(inputAllocation, allocation)
        inputTimeNs = saturatedAdd(inputTimeNs, timeNs)
    }

    fun initialize(input: ExactContinuationInput): ExactContinuation = continuation ?: ExactContinuation(input).also {
        it.account(inputWork, inputAllocation, inputTimeNs)
        continuation = it
    }

    fun clear() {
        inputWork = 0L
        inputAllocation = 0L
        inputTimeNs = 0L
        state = null
        key = null
        headings = null
        statuses = null
        allowStrict = false
        continuation = null
    }

    fun invalidate() {
        val work = usedWork
        val allocation = usedAllocation
        val timeNs = usedTimeNs
        clear()
        accountInput(work, allocation, timeNs)
    }
}

internal class LpContinuationTarget(val basis: Basis?, val metrics: ExactContinuationMetrics)

internal fun captureContinuationTarget(
    model: LpModel,
    solver: LpSolver,
    result: FloatLpResult?,
    limits: ExactContinuationLimits,
    cancellation: ExecutionControl,
    cache: LpExactContinuationCache = LpExactContinuationCache(),
): LpContinuationTarget {
    val budget = ContinuationBudget(cache.remaining(limits), cancellation)
    budget.phase = ContinuationPhase.ADMISSION
    var basis: Basis? = null
    var decline: ContinuationDecline? = null
    try {
        budget.step()
        if (!limits.admitsDimensions(model)) {
            decline = ContinuationDecline.DIMENSION
        } else {
            admitContinuation(model, budget)
            // The hook validates current authority and returns owned target arrays.
            budget.step(bytes = (model.m.toLong() + model.numVars) * 64L)
            basis = solver.continuationBasis(model) ?: if (model.exactState == null) {
                (result?.basis ?: solver.infeasibleBasis)?.let {
                    Basis(it.basicVars.copyOf(), it.status.copyOf(), false)
                }
            } else {
                null
            }
            budget.step()
        }
    } catch (stop: ContinuationStop) {
        decline = stop.reason
        basis = null
    }
    return LpContinuationTarget(basis, cache.settleAdmission(budget, decline))
}

private fun LpExactContinuationCache.settleAdmission(
    budget: ContinuationBudget,
    decline: ContinuationDecline?,
    invalidated: Boolean = false,
): ExactContinuationMetrics {
    val elapsedNs = budget.elapsedNs
    accountInput(budget.work, budget.allocation, elapsedNs)
    return ExactContinuationMetrics(
        work = budget.work,
        allocation = budget.allocation,
        elapsedNs = elapsedNs,
        phase = budget.phase,
        decline = decline,
        invalidated = invalidated,
        workByPhase = budget.workByPhase.toMap(),
        allocationByPhase = budget.allocationByPhase.toMap(),
    )
}

internal class LpContinuationVerification(
    val witness: ExactLpWitness?,
    val conflict: BigRationalConflict?,
    val support: LpExactSupport?,
    val metrics: ExactContinuationMetrics,
    val pointRejection: LpPointRejection? = null,
)

@Suppress("LongParameterList")
internal fun continueRetainedExactLp(
    state: LpExactState,
    cache: LpExactContinuationCache,
    cancellation: ExecutionControl,
    limits: ExactContinuationLimits,
    fullEffort: Boolean,
    allowStrict: Boolean = false,
    shortPivots: Int = EXACT_CONTINUATION_SHORT_PIVOTS,
): LpContinuationVerification? {
    val previous = cache.state ?: return null
    val session = cache.continuation ?: return null
    if (previous.boundRevision == state.boundRevision || previous.baseModel !== state.baseModel ||
        !previous.sameMatrix(state) || !limits.admitsDimensions(state.model.m, state.model.numVars) ||
        previous.rowRevision != state.rowRevision || previous.objectiveRevision != state.objectiveRevision ||
        !session.canRebind || cancellation()
    ) return null

    val admission = ContinuationBudget(cache.remaining(limits), cancellation)
    admission.phase = ContinuationPhase.ADMISSION
    var declined: ContinuationDecline? = null
    try {
        admission.step(state.model.numVars.toLong() + 1L, state.model.numVars.toLong() * 16L)
        if (cache.scalarPeak > limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
    } catch (stop: ContinuationStop) {
        declined = stop.reason
    }
    val admissionMetrics = cache.settleAdmission(admission, declined)
    if (declined != null) return LpContinuationVerification(null, null, null, admissionMetrics)
    return continueRetainedBounds(
        state,
        session,
        cache,
        cancellation,
        limits,
        shortPivots,
        fullEffort,
        admissionMetrics,
        allowStrict,
    )
}

@Suppress("LongParameterList", "CyclomaticComplexMethod", "LongMethod")
private fun continueRetainedBounds(
    state: LpExactState,
    session: ExactContinuation,
    cache: LpExactContinuationCache,
    cancellation: ExecutionControl,
    limits: ExactContinuationLimits,
    shortPivots: Int,
    fullEffort: Boolean,
    selection: ExactContinuationMetrics,
    allowStrict: Boolean,
): LpContinuationVerification {
    val capture = ContinuationBudget(cache.remaining(limits), cancellation)
    var metrics = ExactContinuationMetrics(invalidated = selection.invalidated)
    var pointRejection: LpPointRejection? = null
    var point: ExactLpWitness? = null
    var conflict: BigRationalConflict? = null
    var support: LpExactSupport? = null
    var captureCharged = false
    var captureNs: Long? = null
    try {
        capture.step()
        val authority = captureBoundUpdate(state.model, capture, allowStrict)
        captureNs = capture.elapsedNs
        session.account(capture.work, capture.allocation, captureNs)
        captureCharged = true
        var result = session.resumeBounds(
            authority.update,
            limits.copy(maxPivots = minOf(shortPivots, limits.maxPivots)),
            cancellation,
        )
        if (result.metrics.decline != ContinuationDecline.CANCELLED) {
            cache.state = state
            cache.allowStrict = allowStrict
        }
        metrics = result.metrics
        if (fullEffort && result.metrics.decline == ContinuationDecline.PIVOTS && limits.maxPivots > shortPivots) {
            val next = session.resumeBounds(null, limits, cancellation)
            metrics = combineContinuationMetrics(metrics, next.metrics)
            result = next
        }
        if (result.values != null || result.ray != null) {
            val remaining = cache.remaining(limits)
            val verification = ContinuationBudget(remaining, cancellation)
            verification.phase = ContinuationPhase.VERIFY
            var checked: ReconstructedCertificate? = null
            try {
                verification.step()
                val source = result.values?.take(state.model.n)?.mapIndexed { j, value ->
                    verification.preflight(value, authority.origins[j])
                    verification.fraction(value + authority.origins[j])
                }
                checked = verifyRationalCertificate(
                    state,
                    sourcePrimal = source,
                    ray = result.ray,
                    cancellation = if (cancellation.workScheduled()) {
                        cancellation
                    } else {
                        remaining.maxTimeNs?.let { cap ->
                            cancellation or ExecutionControl.until(
                                TimeSource.Monotonic.markNow() + (cap - verification.elapsedNs).nanoseconds,
                            )
                        } ?: cancellation
                    },
                    limits = ReconstructionLimits(
                        maxCoordinates = remaining.maxColumns,
                        maxEntries = remaining.maxCells,
                        maxWork = (remaining.maxWork - verification.work).coerceAtLeast(0),
                        maxAllocation = (remaining.maxAllocation - verification.allocation).coerceAtLeast(0),
                        maxBits = remaining.maxBits,
                    ),
                )
                pointRejection = checked.pointRejection
                point = checked.witness
                conflict = checked.conflict
                support = checked.conflictSupport
                metrics = metrics.copy(
                    phase = ContinuationPhase.VERIFY,
                    checks = 1,
                    restarts = metrics.restarts + checked.metrics.vectorRestarts,
                    decline = if (point == null && conflict == null) {
                        if (checked.metrics.decline == ReconstructionDecline.CANCELLED && !cancellation()) {
                            ContinuationDecline.TIME
                        } else {
                            checked.metrics.decline?.continuationDecline() ?: ContinuationDecline.CANDIDATE
                        }
                    } else {
                        null
                    },
                )
            } finally {
                val work = verification.work + (checked?.metrics?.work ?: 0L)
                val bytes = verification.allocation + (checked?.metrics?.allocation ?: 0L)
                session.account(work, bytes, verification.elapsedNs)
                metrics = metrics.copy(
                    work = metrics.work + work,
                    allocation = metrics.allocation + bytes,
                    elapsedNs = metrics.elapsedNs + verification.elapsedNs,
                    workByPhase = addContinuationCosts(
                        metrics.workByPhase,
                        mapOf(ContinuationPhase.VERIFY to work),
                    ),
                    allocationByPhase = addContinuationCosts(
                        metrics.allocationByPhase,
                        mapOf(ContinuationPhase.VERIFY to bytes),
                    ),
                )
            }
        }
    } catch (stop: ContinuationStop) {
        metrics = metrics.copy(
            phase = if (captureCharged) ContinuationPhase.VERIFY else capture.phase,
            decline = stop.reason,
        )
    } finally {
        if (captureNs == null) captureNs = capture.elapsedNs
        if (!captureCharged) cache.accountInput(capture.work, capture.allocation, requireNotNull(captureNs))
    }
    metrics = metrics.copy(
        work = metrics.work + capture.work,
        allocation = metrics.allocation + capture.allocation,
        elapsedNs = metrics.elapsedNs + requireNotNull(captureNs),
        invalidated = selection.invalidated,
        success = point != null || conflict != null,
        workByPhase = addContinuationCosts(metrics.workByPhase, capture.workByPhase),
        allocationByPhase = addContinuationCosts(metrics.allocationByPhase, capture.allocationByPhase),
    )
    return LpContinuationVerification(
        point, conflict, support, combineContinuationMetrics(selection, metrics),
        pointRejection.takeIf {
            metrics.phase == ContinuationPhase.VERIFY && metrics.decline == ContinuationDecline.CANDIDATE
        },
    )
}

internal fun continueExactLp(
    model: LpModel,
    basis: Basis?,
    cache: LpExactContinuationCache = LpExactContinuationCache(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    limits: ExactContinuationLimits = ExactContinuationLimits(),
    shortPivots: Int = EXACT_CONTINUATION_SHORT_PIVOTS,
    fullEffort: Boolean = true,
    targetMetrics: ExactContinuationMetrics = ExactContinuationMetrics(),
    allowStrict: Boolean = false,
): LpContinuationVerification {
    require(shortPivots >= 0)
    if (targetMetrics.decline != null) return LpContinuationVerification(null, null, null, targetMetrics)
    val selection = selectContinuation(model, basis, cache, limits, cancellation, targetMetrics, allowStrict)
    if (selection.decline != null) return LpContinuationVerification(null, null, null, selection)
    val retainedState = model.exactState
    val retainedSession = cache.continuation
    if (retainedState != null && retainedSession != null && retainedSession.canRebind && !selection.invalidated) {
        return continueRetainedBounds(
            retainedState,
            retainedSession,
            cache,
            cancellation,
            limits,
            shortPivots,
            fullEffort,
            selection,
            allowStrict,
        )
    }
    val invalidated = selection.invalidated
    val capture = ContinuationBudget(cache.remaining(limits), cancellation)
    var metrics = ExactContinuationMetrics(invalidated = invalidated)
    var pointRejection: LpPointRejection? = null
    var point: ExactLpWitness? = null
    var conflict: BigRationalConflict? = null
    var support: LpExactSupport? = null
    var captureCharged = false
    var captureNs: Long? = null
    try {
        capture.step()
        val authority = captureContinuation(model, requireNotNull(basis), capture, allowStrict)
        val session = cache.initialize(authority.input)
        captureNs = capture.elapsedNs
        session.account(capture.work, capture.allocation, captureNs)
        captureCharged = true
        var result = session.resume(
            limits.copy(maxPivots = minOf(shortPivots, limits.maxPivots)),
            cancellation,
            replacement = authority.input,
        )
        metrics = result.metrics
        if (fullEffort && result.metrics.decline == ContinuationDecline.PIVOTS && limits.maxPivots > shortPivots) {
            val next = session.resumeBounds(null, limits, cancellation)
            metrics = combineContinuationMetrics(metrics, next.metrics)
            result = next
        }
        if (result.values != null || result.ray != null) {
            val remaining = cache.remaining(limits)
            val verification = ContinuationBudget(remaining, cancellation)
            verification.phase = ContinuationPhase.VERIFY
            var checked: ReconstructedCertificate? = null
            try {
                verification.step()
                val source = result.values?.take(model.n)?.mapIndexed { j, value ->
                    verification.preflight(value, authority.origins[j])
                    verification.fraction(value + authority.origins[j])
                }
                checked = verifyRationalCertificate(
                    model,
                    sourcePrimal = source,
                    ray = result.ray,
                    cancellation = if (cancellation.workScheduled()) {
                        cancellation
                    } else {
                        remaining.maxTimeNs?.let { cap ->
                            // The cap's remainder is a deadline, so a phase handed this token can budget a share of it.
                            cancellation or ExecutionControl.until(
                                TimeSource.Monotonic.markNow() + (cap - verification.elapsedNs).nanoseconds,
                            )
                        } ?: cancellation
                    },
                    limits = ReconstructionLimits(
                        maxCoordinates = remaining.maxColumns,
                        maxEntries = remaining.maxCells,
                        maxWork = (remaining.maxWork - verification.work).coerceAtLeast(0),
                        maxAllocation = (remaining.maxAllocation - verification.allocation).coerceAtLeast(0),
                        maxBits = remaining.maxBits,
                    ),
                )
                // Complete proof packages survive a later decline; scoped publication still checks cancellation.
                pointRejection = checked.pointRejection
                point = checked.witness
                conflict = checked.conflict
                support = checked.conflictSupport
                metrics = metrics.copy(
                    phase = ContinuationPhase.VERIFY,
                    checks = 1,
                    restarts = metrics.restarts + checked.metrics.vectorRestarts,
                    decline = if (point == null && conflict == null) {
                        if (checked.metrics.decline == ReconstructionDecline.CANCELLED && !cancellation()) {
                            ContinuationDecline.TIME
                        } else {
                            checked.metrics.decline?.continuationDecline() ?: ContinuationDecline.CANDIDATE
                        }
                    } else {
                        null
                    },
                )
            } finally {
                val work = verification.work + (checked?.metrics?.work ?: 0L)
                val bytes = verification.allocation + (checked?.metrics?.allocation ?: 0L)
                session.account(work, bytes, verification.elapsedNs)
                metrics = metrics.copy(
                    work = metrics.work + work,
                    allocation = metrics.allocation + bytes,
                    elapsedNs = metrics.elapsedNs + verification.elapsedNs,
                    workByPhase = addContinuationCosts(
                        metrics.workByPhase,
                        mapOf(ContinuationPhase.VERIFY to work),
                    ),
                    allocationByPhase = addContinuationCosts(
                        metrics.allocationByPhase,
                        mapOf(ContinuationPhase.VERIFY to bytes),
                    ),
                )
            }
        }
    } catch (stop: ContinuationStop) {
        metrics = metrics.copy(
            phase = if (captureCharged) ContinuationPhase.VERIFY else capture.phase,
            decline = stop.reason,
        )
    } finally {
        if (captureNs == null) captureNs = capture.elapsedNs
        if (!captureCharged) cache.accountInput(capture.work, capture.allocation, requireNotNull(captureNs))
    }
    metrics = metrics.copy(
        work = metrics.work + capture.work,
        allocation = metrics.allocation + capture.allocation,
        elapsedNs = metrics.elapsedNs + requireNotNull(captureNs),
        invalidated = invalidated,
        success = point != null || conflict != null,
        workByPhase = addContinuationCosts(metrics.workByPhase, capture.workByPhase),
        allocationByPhase = addContinuationCosts(metrics.allocationByPhase, capture.allocationByPhase),
    )
    return LpContinuationVerification(
        point, conflict, support, combineContinuationMetrics(selection, metrics),
        pointRejection.takeIf {
            metrics.phase == ContinuationPhase.VERIFY && metrics.decline == ContinuationDecline.CANDIDATE
        },
    )
}

internal fun ExactContinuationLimits.admitsDimensions(model: LpModel): Boolean =
    admitsDimensions(model.m, model.numVars)

internal fun ExactContinuationLimits.fundedFor(
    work: Long? = null,
    allocation: Long? = null,
    cache: LpExactContinuationCache? = null,
): ExactContinuationLimits {
    if (work == null && allocation == null) return this
    val workGrant = work?.coerceAtLeast(0L)
    val allocationGrant = allocation?.coerceAtLeast(0L) ?: workGrant?.let(::fundedAllocation)
    val workCeiling = workGrant?.let { grant ->
        if (cache == null) grant else saturatedAdd(cache.usedWork, grant)
    } ?: maxWork
    val allocationCeiling = allocationGrant?.let { grant ->
        if (cache == null) grant else saturatedAdd(cache.usedAllocation, grant)
    } ?: maxAllocation
    return copy(
        maxWork = minOf(maxWork, workCeiling),
        maxAllocation = minOf(maxAllocation, allocationCeiling),
    )
}

internal fun ReconstructionDecline.continuationDecline(): ContinuationDecline = when (this) {
    ReconstructionDecline.CANCELLED -> ContinuationDecline.CANCELLED
    ReconstructionDecline.WORK -> ContinuationDecline.WORK
    ReconstructionDecline.ALLOCATION -> ContinuationDecline.ALLOCATION
    ReconstructionDecline.BITS -> ContinuationDecline.BITS
    ReconstructionDecline.DIMENSION -> ContinuationDecline.DIMENSION
    else -> ContinuationDecline.CANDIDATE
}

private fun admitContinuation(model: LpModel, budget: ContinuationBudget) {
    if (!budget.limits.admitsDimensions(model)) {
        throw ContinuationStop(ContinuationDecline.DIMENSION)
    }
    val size = model.exactState?.model?.keySize ?: model.csc.colVal.size.toLong() * 3L + model.numVars * 16L
    budget.step(size + model.numVars, size * 8L)
    // These are the only rational values compared by the target's current-state guard.
    model.exactState?.model?.let { source ->
        repeat(model.numVars) { j ->
            source.column(j).bounds.lower?.let { budget.fraction(it.number.value) }
            source.column(j).bounds.upper?.let { budget.fraction(it.number.value) }
        }
    }
}

@Suppress("ThrowsCount")
private fun selectContinuation(
    model: LpModel,
    basis: Basis?,
    cache: LpExactContinuationCache,
    limits: ExactContinuationLimits,
    cancellation: ExecutionControl,
    exported: ExactContinuationMetrics,
    allowStrict: Boolean,
): ExactContinuationMetrics {
    val budget = ContinuationBudget(cache.remaining(limits), cancellation)
    budget.phase = ContinuationPhase.ADMISSION
    var decline: ContinuationDecline? = null
    var invalidated = false
    try {
        budget.step()
        if (basis == null) throw ContinuationStop(ContinuationDecline.NO_BASIS)
        admitContinuation(model, budget)
        if (basis.basicVars.size != model.m || basis.status.size != model.numVars) {
            throw ContinuationStop(ContinuationDecline.INVALID_BASIS)
        }
        val key = if (model.exactState == null) {
            var size = model.n.toLong() * 16L + model.m * 16L + model.csc.colVal.size.toLong() * 3L
            model.doubleView?.let { size += it.colVal.size.toLong() * 3L }
            for (premises in model.rowPremises) {
                budget.step()
                if (premises != null) size += premises.vars.size.toLong() * 3L + premises.boolLits.size
            }
            val capped = minOf(size, MAX_EXACT_STATE_KEY_VALUES)
            budget.step(capped * 4L, capped * 64L)
            exactLpStateKey(model)
        } else {
            null
        }
        budget.step(model.numVars.toLong() + model.m, (model.numVars.toLong() + model.m) * 32L)
        val headings = basis.basicVars.toList()
        val statuses = basis.status.toList()
        val sameAuthority = if (model.exactState != null) {
            cache.state === model.exactState
        } else {
            key != null && cache.key?.contentEquals(key) == true
        }
        val matching = sameAuthority && cache.headings == headings && cache.statuses == statuses &&
            cache.allowStrict == allowStrict
        val retained = model.exactState?.let { state ->
            cache.state?.let { previous ->
                previous.baseModel === state.baseModel && previous.sameMatrix(state) &&
                    previous.objectiveRevision == state.objectiveRevision && cache.continuation?.canRebind == true
            }
        } == true
        budget.step()
        if (!matching) {
            if (!retained) {
                invalidated = cache.headings != null
                cache.invalidate()
            }
            cache.state = model.exactState
            cache.key = key
            cache.headings = headings
            cache.statuses = statuses
            cache.allowStrict = allowStrict
        }
        if (cache.scalarPeak > limits.maxBits) throw ContinuationStop(ContinuationDecline.BITS)
    } catch (stop: ContinuationStop) {
        decline = stop.reason
    }
    return combineContinuationMetrics(exported, cache.settleAdmission(budget, decline, invalidated))
}

private class ContinuationAuthority(val input: ExactContinuationInput, val origins: List<BigFraction>)
private class ContinuationBoundAuthority(val update: ExactContinuationBoundUpdate, val origins: List<BigFraction>)

private fun captureBoundUpdate(
    source: ExactLpModel,
    budget: ContinuationBudget,
    allowStrict: Boolean,
): ContinuationBoundAuthority {
    if (!budget.limits.admitsDimensions(source.m, source.numVars)) {
        throw ContinuationStop(ContinuationDecline.DIMENSION)
    }
    budget.step(source.numVars.toLong() + 1L, source.numVars.toLong() * 32L)
    var satisfaction = true
    if (!allowStrict) {
        repeat(source.numVars) {
            if (!budget.fraction(source.objective.cost(it).value).isZero) satisfaction = false
        }
    }
    val bounds = List(source.numVars) { source.effectiveBounds(it) }
    val strict = (satisfaction || allowStrict) && bounds.any {
        budget.step()
        it.lower?.strict == true || it.upper?.strict == true
    }
    if (strict) budget.step(2L * source.numVars, 32L * source.numVars)
    val update = ExactContinuationBoundUpdate(
        lower = bounds.map { it.lower?.number?.value?.let(budget::fraction) },
        upper = bounds.map { it.upper?.number?.value?.let(budget::fraction) },
        lowerStrict = if (strict) bounds.map { it.lower?.strict == true } else emptyList(),
        upperStrict = if (strict) bounds.map { it.upper?.strict == true } else emptyList(),
    )
    return ContinuationBoundAuthority(update, List(source.n) { budget.fraction(source.column(it).origin.value) })
}

private fun captureContinuation(
    model: LpModel,
    basis: Basis,
    budget: ContinuationBudget,
    allowStrict: Boolean = false,
): ContinuationAuthority {
    if (!budget.limits.admitsDimensions(model)) {
        throw ContinuationStop(ContinuationDecline.DIMENSION)
    }
    val size = model.exactState?.model?.keySize ?: model.csc.colVal.size.toLong() * 3L + model.numVars * 16L
    budget.step(size, size * 64L)
    if (!model.finiteExactInput()) throw ContinuationStop(ContinuationDecline.INVALID_INPUT)
    val columns = List(model.n) { j ->
        buildList {
            model.forEachRationalColumn(j) { row, value ->
                budget.step(bytes = 32)
                add(row to budget.fraction(value))
            }
        }
    }
    var satisfaction = true
    repeat(model.numVars) {
        if (!budget.fraction(model.exactCost(it)).isZero) satisfaction = false
    }
    budget.fraction(model.exactConstant())
    model.exactState?.model?.objective?.let {
        budget.fraction(it.scale.value)
        budget.fraction(it.externalConstant.value)
    }
    val bounds = List(model.numVars) { model.exactBounds(it) }
    val strict = (satisfaction || allowStrict) && bounds.any {
        budget.step()
        it.lower?.strict == true || it.upper?.strict == true
    }
    if (strict) budget.step(2L * model.numVars, 32L * model.numVars)
    val input = ExactContinuationInput(
        columns,
        List(model.m) { budget.fraction(model.exactRhs(it)) },
        bounds.map { it.lower?.number?.value?.let(budget::fraction) },
        bounds.map { it.upper?.number?.value?.let(budget::fraction) },
        basis.basicVars.toList(),
        basis.status.map {
            when (it) {
                VarStatus.BASIC -> ContinuationStatus.BASIC
                VarStatus.AT_LOWER -> ContinuationStatus.LOWER
                VarStatus.AT_UPPER -> ContinuationStatus.UPPER
                VarStatus.FIXED -> ContinuationStatus.FIXED
                VarStatus.FREE -> ContinuationStatus.FREE
            }
        },
        lowerStrict = if (strict) bounds.map { it.lower?.strict == true } else emptyList(),
        upperStrict = if (strict) bounds.map { it.upper?.strict == true } else emptyList(),
    )
    return ContinuationAuthority(input, List(model.n) { budget.fraction(model.exactShift(it)) })
}

private fun combineContinuationMetrics(a: ExactContinuationMetrics, b: ExactContinuationMetrics) = b.copy(
    builds = a.builds + b.builds, imports = a.imports + b.imports, pivots = a.pivots + b.pivots,
    repairs = a.repairs + b.repairs, restarts = a.restarts + b.restarts,
    work = a.work + b.work, allocation = a.allocation + b.allocation, elapsedNs = a.elapsedNs + b.elapsedNs,
    workByPhase = addContinuationCosts(a.workByPhase, b.workByPhase),
    allocationByPhase = addContinuationCosts(a.allocationByPhase, b.allocationByPhase),
)

private fun addContinuationCosts(a: Map<ContinuationPhase, Long>, b: Map<ContinuationPhase, Long>) =
    (a.keys + b.keys).associateWith { (a[it] ?: 0L) + (b[it] ?: 0L) }
