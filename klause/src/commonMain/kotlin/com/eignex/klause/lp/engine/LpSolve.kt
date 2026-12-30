package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.simplex.exact.ContinuationDecline
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.simplex.exact.ExactContinuationMetrics
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.runFinally
import com.eignex.util.numbers.BigFraction
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.saturatedAdd
import com.eignex.util.numbers.unaryMinus
import kotlin.time.Duration
import kotlin.time.TimeSource

internal data class LpCertificationGrant(val work: Long, val allocation: Long) {
    fun restrict(limits: ReconstructionLimits): ReconstructionLimits = limits.copy(
        maxWork = minOf(limits.maxWork, work),
        maxAllocation = minOf(limits.maxAllocation, allocation),
    )

    fun restrict(limits: ExactBasisLimits): ExactBasisLimits = limits.copy(
        factor = limits.factor.copy(work = minOf(limits.factor.work, work),
            allocationBytes = minOf(limits.factor.allocationBytes, allocation)),
        verification = restrict(limits.verification),
    )
}

// Bounds and witnesses remain independently available even when neither proves attainment. ATTAINED_OPTIMUM is exact:
// an exact witness meeting an exact bound. TOLERANCE_OPTIMUM is a float optimum the caller accepted under its own
// tolerance semantics, whose primal and objective are not exact.
internal enum class LpVerdict {
    CERTIFIED_BOUND,
    FEASIBLE,
    ATTAINED_OPTIMUM,
    TOLERANCE_OPTIMUM,
    INFEASIBLE,
    UNBOUNDED,
    INDETERMINATE,
}

internal class ExactLpWitness(
    val primal: List<BigFraction>,
    val objective: BigFraction,
    checkedState: LpExactState? = null,
    private val checkedBits: Int = Int.MAX_VALUE,
) {
    private val checkedBounds = checkedState?.boundSnapshotIdentity

    fun certifiesBounds(state: LpExactState, maximumBits: Int): Boolean =
        checkedBounds === state.boundSnapshotIdentity && checkedBits <= maximumBits
}

internal class ExactLpUnboundedness(val witness: ExactLpWitness, val direction: List<BigFraction>)

internal class CertifiedLpBound(
    val value: BigFraction,
    val certificate: IntegerCertificate? = null,
    val support: LpExactSupport? = null,
    dualMultipliers: List<BigFraction>? = null,
) {
    private val capturedDualMultipliers = dualMultipliers?.toList()
    val dualMultipliers: List<BigFraction>? get() = capturedDualMultipliers?.toList()
}

internal data class LpExactCitedSide(val column: Int, val upper: Boolean, val side: ExactLpSide, val witness: Long?)

internal class LpExactSupport(
    val state: LpExactState,
    val rows: List<Pair<Int, ExactLpRow>>,
    val sides: List<LpExactCitedSide>,
)

internal fun LpBoundConflict.support(state: LpExactState): LpExactSupport {
    val row = column - state.model.n
    return LpExactSupport(
        state,
        if (row >= 0) listOf(row to state.model.row(row)) else emptyList(),
        listOf(lower, upper).map { LpExactCitedSide(it.column, it.upper, it.side, it.witness) },
    )
}

// Exact evidence uses original coordinates and minimized objective units.
internal class CertifiedLpResult(
    val float: FloatLpResult?,
    val bound: CertifiedLpBound?,
    val witness: ExactLpWitness?,
    val farkasRay: LongArray?,
    val rationalConflict: BigRationalConflict?,
    private val integralObjective: Boolean,
    private val safeBound: () -> Double?,
    val unboundedness: ExactLpUnboundedness? = null,
    val boundConflict: LpBoundConflict? = null,
    val conflictSupport: LpExactSupport? = null,
    val reconstruction: ReconstructionMetrics? = null,
    val basisVerification: ExactBasisMetrics? = null,
    val continuation: ExactContinuationMetrics? = null,
    val refinement: LpRefinementMetrics? = null,
    val exactPoint: ExactPointRecovery? = null,
    // A float optimum accepted under tolerance semantics in place of exact evidence; its primal is not exact.
    val floatOptimum: FloatLpResult? = null,
    val certificationReused: Boolean = false,
    // Numerical refutation only; an empty ray has no combination a learned clause can cite.
    val floatInfeasibility: LongArray? = null,
    // Numerical unboundedness only: the engine's iterate and ray, accepted under tolerance semantics in place of exact
    // evidence.
    val floatUnboundedness: FloatLpRecession? = null,
) {
    // A numerical refutation is the engine's under its own tolerances, so no point within the source tolerance
    // escapes it; an exact refutation holds only for the model as stated.
    val refutesWithinTolerance: Boolean get() = floatInfeasibility != null
    val verdict: LpVerdict = when {
        floatOptimum != null -> LpVerdict.TOLERANCE_OPTIMUM
        floatInfeasibility != null || farkasRay != null || rationalConflict != null || boundConflict != null ->
            LpVerdict.INFEASIBLE
        unboundedness != null || floatUnboundedness != null -> LpVerdict.UNBOUNDED
        witness != null && bound?.value == witness.objective -> LpVerdict.ATTAINED_OPTIMUM
        witness != null -> LpVerdict.FEASIBLE
        bound != null -> LpVerdict.CERTIFIED_BOUND
        else -> LpVerdict.INDETERMINATE
    }
    val infeasibleRows: IntArray? get() = rationalConflict?.rows
    val certificate: IntegerCertificate? get() = bound?.certificate
    val lowerBound: BigFraction? get() = bound?.value
    val exactPrimal: List<BigFraction>? get() = witness?.primal

    // This ceiling concerns the integer source objective, not attainment of the continuous relaxation.
    val integerObjectiveLowerBound: Long? get() = if (integralObjective) lowerBound?.ceilLongOrNull() else null
    val safeLowerBound: Double? by lazy(safeBound)
}

internal fun solveAndCertify(
    model: ExactLpModel,
    warm: ExactLpBasis? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    context: LpSolveContext = LpSolveContext.Production,
    counterResults: LpCounterResults? = null,
    pricing: LpPricingOptions = LpPricingOptions(),
    observer: LpCertificationObserver? = null,
    refinementLimits: LpRefinementLimits? = null,
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    continuationLimits: ExactContinuationLimits = context.continuationLimits,
): CertifiedLpResult {
    val state = LpExactState(model)
    if (!context.numericalDeductions) {
        certifyBoundConflict(state, cancellation, context.certificationPolicy, observer, claim)?.let { return it }
    }
    val working = state.toWorkingModel()
    if (working == null || (warm != null && !warm.validFor(model))) {
        counterResults?.declineStorage()
        return CertifiedLpResult(null, null, null, null, null, false, { null })
    }
    val basis = warm?.let {
        Basis(
            IntArray(model.m) { row -> it.heading(row) },
            Array(model.numVars) { column -> VarStatus.valueOf(it.status(column).name) },
            captureEligible = false,
        )
    }
    return solveAndCertify(
        working,
        basis,
        cancellation,
        observer = observer,
        context = context,
        counterResults = counterResults,
        pricing = pricing,
        refinementLimits = refinementLimits,
        claim = claim,
        continuationLimits = continuationLimits,
    )
}

internal fun certifyBoundConflict(
    state: LpExactState,
    cancellation: ExecutionControl,
    policy: LpCertificationPolicy,
    observer: LpCertificationObserver?,
    claim: LpClaim,
): CertifiedLpResult? {
    val conflict = state.conflict ?: return null
    val observation = observer as? LpClaimObservation ?: observer?.let { LpClaimObservation(claim, it) }
    fun stopped(): Boolean = cancellation().also { if (it) observation?.refuse("CANCELLED") }
    val accepted = if (stopped())
        null else {
        observation?.observe(LpCertifier.EXACT_FARKAS, true, LpCertifierCost.Reported)
        policy.acceptNullable(LpCertifier.EXACT_FARKAS, conflict)?.takeUnless { stopped() }.also {
            if (it == null && !stopped()) observation?.refuse("POLICY_REFUSED")
        }
    }
    val support = accepted?.support(state)
    return CertifiedLpResult(
        null, null, null, null, null, false, { null },
        boundConflict = accepted,
        conflictSupport = support,
    ).also { if (observer !is LpClaimObservation) observation?.finish(it, false) }
}

// Float termination hints never determine the proof strength. A float solve stopped by `workLimit` (0: unbounded)
// supplies at most a candidate to certify.
internal fun solveAndCertify(
    model: LpModel,
    warm: Basis? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    workLimit: Long = 0L,
    componentSplit: Boolean = true,
    observer: LpCertificationObserver? = null,
    context: LpSolveContext = LpSolveContext.Production,
    counterResults: LpCounterResults? = null,
    pricing: LpPricingOptions = LpPricingOptions(),
    refinementLimits: LpRefinementLimits? = null,
    floatAccept: ((FloatLpResult) -> Boolean)? = null,
    floatOffset: Double = 0.0,
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    acceptFloatInfeasibility: Boolean = false,
    continuationLimits: ExactContinuationLimits = context.continuationLimits,
): CertifiedLpResult {
    val solve = CertifiedSolve(
        cancellation, workLimit, componentSplit, observer, context, pricing, refinementLimits, floatOffset, claim,
        acceptFloatInfeasibility, continuationLimits,
    )
    if (claim == LpClaim.ATTAINED_OPTIMUM && floatAccept != null && workLimit == 0L &&
        model.exactState == null && model.floatProjectionAuthoritative()
    ) {
        return solve.certifyProjected(model, warm, counterResults, floatAccept)
    }
    val authoritative = if (model.exactState != null) model else solve.importedAuthority(model)
    if (authoritative == null) return CertifiedLpResult(null, null, null, null, null, false, { null })
    return solve.certifyAuthoritative(model, authoritative, warm, counterResults, floatAccept)
}

private class CertifiedSolve(
    val cancellation: ExecutionControl,
    val workLimit: Long,
    val componentSplit: Boolean,
    val observer: LpCertificationObserver?,
    val context: LpSolveContext,
    val pricing: LpPricingOptions,
    val refinementLimits: LpRefinementLimits?,
    val floatOffset: Double,
    val claim: LpClaim,
    val acceptFloatInfeasibility: Boolean,
    val continuationLimits: ExactContinuationLimits,
) {
    inline fun solved(
        model: LpModel,
        warm: Basis?,
        certify: (LpSolver, FloatLpResult?) -> CertifiedLpResult,
    ): CertifiedLpResult = newLpSolver(
        model,
        cancellation,
        componentSplit,
        context.tunedEngineFactory,
        pricing,
        workLimit,
        numericalDeductions = context.numericalDeductions,
        feasibilityTolerance = context.feasibilityTolerance,
        tuning = context.tuning,
    ).use { solver ->
        solver.deferUnscaledSourceDiagnostics()
        val result = try {
            solver.solve(warm)
        } finally {
            observer?.observeSolve(solver.lastMetrics, solver is ComponentLpSolverCapability)
        }
        certify(solver, result)
    }

    fun importedAuthority(model: LpModel): LpModel? {
        val timer = LpPhaseTimer(observer, LpSolvePhase.AUTHORITATIVE_IMPORT)
        val working = model.authoritativeModel()?.let { LpExactState(it).toWorkingModel() }
        timer.finish(if (working != null) "IMPORTED" else "DECLINED")
        return working
    }
}

// A faithful source projection supplies the same float candidate without allocating a trail or rational matrix.
// A refusal imports authority for a warm solve and the proof ladder. A work-capped source keeps its single-pass
// route: even a second warm factorization would consume part of that invocation's float allowance.
private fun CertifiedSolve.certifyProjected(
    model: LpModel,
    warm: Basis?,
    counterResults: LpCounterResults?,
    floatAccept: (FloatLpResult) -> Boolean,
): CertifiedLpResult = solved(model, warm) { solver, result ->
    if (cancellation()) return@solved CertifiedLpResult(null, null, null, null, null, false, { null })
    if (context.numericalDeductions && acceptFloatInfeasibility) {
        numericalLpRefutation(
            model, solver, result, cancellation, observer, context.feasibilityTolerance, context.tuning,
        )?.let { return@solved it }
    }
    var sourceRefused = false
    if (result != null && result.optimal) {
        val timer = LpPhaseTimer(observer, LpSolvePhase.SOURCE_FLOAT_ACCEPTANCE)
        // Numerical deductions take the engine's optimality on its scaled model as the optimum; exact deductions need
        // the float duals to bound the objective.
        val dualAccepted = context.numericalDeductions || floatDualFeasible(model, result, floatOffset)
        val accepted = dualAccepted && floatAccept(result)
        sourceRefused = dualAccepted && !accepted
        timer.finish(if (accepted) "ACCEPTED" else "REFUSED")
        if (accepted && !cancellation()) {
            return@solved CertifiedLpResult(result, null, null, null, null, false, { null }, floatOptimum = result)
        }
        // Numerical deductions never complete exactly: a float optimum the caller refuses leaves the solve undecided.
        if (sourceRefused && context.numericalDeductions) {
            return@solved CertifiedLpResult(null, null, null, null, null, false, { null })
        }
    }
    // Numerical deductions read this solve alone: an unbounded stop stands on its ray, and any other stop leaves the LP
    // undecided rather than importing authority for exact work.
    if (context.numericalDeductions) {
        val unbounded = if (acceptFloatInfeasibility) {
            numericalLpUnboundedness(model, solver, result, floatAccept, cancellation, observer)
        } else null
        return@solved unbounded ?: CertifiedLpResult(null, null, null, null, null, false, { null })
    }
    if (cancellation()) return@solved CertifiedLpResult(null, null, null, null, null, false, { null })
    val authoritative = importedAuthority(model)
        ?: return@solved CertifiedLpResult(null, null, null, null, null, false, { null })
    certifyAuthoritative(
        model, authoritative, result?.basis ?: warm, counterResults, floatAccept.takeUnless { sourceRefused },
    )
}

private fun CertifiedSolve.certifyAuthoritative(
    model: LpModel,
    authoritative: LpModel,
    warm: Basis?,
    counterResults: LpCounterResults?,
    floatAccept: ((FloatLpResult) -> Boolean)?,
): CertifiedLpResult {
    val policy = context.certificationPolicy
    val counters = if (authoritative === model) {
        counterResults
    } else {
        counterResults?.let { source ->
            LpCounterResults().also { imported ->
                source.read(model, policy)?.let { imported.remember(authoritative, it, policy) }
            }
        }
    }
    val certified = solved(authoritative, warm) { solver, result ->
        LpCertificationSession(context, pricing).use { certification ->
            certification.certify(
                authoritative, solver, result, cancellation, observer, counters,
                refinementLimits, floatAccept, floatOffset, claim, acceptFloatInfeasibility, continuationLimits,
                workLimit = workLimit,
            )
        }
    }
    if (certified.floatOptimum != null || certified.floatInfeasibility != null ||
        certified.floatUnboundedness != null || authoritative === model
    ) {
        return certified
    }
    if ((certified.witness?.let { checkedLpWitness(model, it.primal) } == null && certified.witness != null) ||
        certified.rationalConflict?.let { !checkedLpConflict(model, it) } == true || cancellation()
    ) {
        return CertifiedLpResult(null, null, null, null, null, false, { null })
    }
    counterResults?.remember(model, certified, policy)
    return certified
}

// Observer failures cannot replace an exception from the numerical operation.
// Certifies only the supplied solve and its current basis; source solves import authority before allocation.
internal fun certifyLpResult(
    model: LpModel,
    solver: LpSolver,
    result: FloatLpResult?,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    counterResults: LpCounterResults? = null,
    continuationCache: LpExactContinuationCache = LpExactContinuationCache(),
    continuationLimits: ExactContinuationLimits = ExactContinuationLimits(),
    fullContinuation: Boolean = true,
    refinement: LpRefinementRequest? = null,
    sparsePointRecovery: Boolean = false,
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    reconstructionLimits: ReconstructionLimits? = null,
    basisLimits: ExactBasisLimits = ExactBasisLimits(),
    certificationGrant: (() -> LpCertificationGrant)? = null,
    boundTarget: BigFraction? = null,
    allowBoundReconstruction: Boolean = true,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    strictEndpointBasisBackoff: ExponentialAttemptBackoff? = null,
    allowContinuation: Boolean = true,
): CertifiedLpResult {
    require(certificationGrant == null ||
        (observer != null && (claim == LpClaim.ATTAINED_OPTIMUM || claim == LpClaim.FEASIBLE_COMPLETION)))
    val observation = observer as? LpClaimObservation ?: observer?.let { LpClaimObservation(claim, it) }
    val pairing = observer?.let { LpRejectionPairing() }
    var completed = false
    return runFinally({ pairing?.report(requireNotNull(observer), completed) }) {
        val certWork = solveCertificationWork(0L, 0L, cancellation)
        val effectiveLimits = reconstructionLimits ?: ReconstructionLimits().sizedFor(
            model,
            work = certWork,
        )
        val certified = certifyLpResultWithin(
            model, solver, result, cancellation, observation, policy, counterResults, continuationCache,
            continuationLimits.fundedFor(certWork, cache = continuationCache), fullContinuation, refinement,
            sparsePointRecovery, claim, pairing, effectiveLimits, basisLimits.fundedFor(certWork), certificationGrant,
            boundTarget, allowBoundReconstruction, tuning, strictEndpointBasisBackoff, allowContinuation,
        )
        completed = true
        if (observer !is LpClaimObservation) observation?.finish(certified, certified.certificationReused)
        certified
    }
}

private fun certifyLpResultWithin(
    model: LpModel,
    solver: LpSolver,
    result: FloatLpResult?,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    counterResults: LpCounterResults? = null,
    continuationCache: LpExactContinuationCache = LpExactContinuationCache(),
    continuationLimits: ExactContinuationLimits = ExactContinuationLimits(),
    fullContinuation: Boolean = true,
    refinement: LpRefinementRequest? = null,
    sparsePointRecovery: Boolean = false,
    claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
    pairing: LpRejectionPairing? = null,
    reconstructionLimits: ReconstructionLimits = ReconstructionLimits(),
    basisLimits: ExactBasisLimits = ExactBasisLimits(),
    certificationGrant: (() -> LpCertificationGrant)?,
    boundTarget: BigFraction?,
    allowBoundReconstruction: Boolean = true,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    strictEndpointBasisBackoff: ExponentialAttemptBackoff? = null,
    allowContinuation: Boolean = true,
): CertifiedLpResult {
    val meteredProofs = certificationGrant != null
    val feasibleOnly = claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION
    val continueFeasibility = allowContinuation && (!meteredProofs || claim == LpClaim.FEASIBLE_COMPLETION)
    var capturedTarget: LpContinuationTarget? = null
    var settledTarget = false

    // Continuation reports target export as part of its cost. Other stages leave room for that pending debit.
    fun remainingGrant() = certificationGrant?.invoke()?.let { grant ->
        val pending = capturedTarget?.metrics.takeUnless { settledTarget }
        LpCertificationGrant((grant.work - (pending?.work ?: 0L)).coerceAtLeast(0L),
            (grant.allocation - (pending?.allocation ?: 0L)).coerceAtLeast(0L))
    }
    fun reconstructionGrant() = remainingGrant()?.restrict(reconstructionLimits) ?: reconstructionLimits
    fun basisGrant() = remainingGrant()?.restrict(basisLimits) ?: basisLimits
    fun continuationGrant() = certificationGrant?.invoke()?.let { grant ->
        continuationLimits.copy(maxWork = minOf(continuationLimits.maxWork, grant.work),
            maxAllocation = minOf(continuationLimits.maxAllocation, grant.allocation))
    } ?: continuationLimits
    fun reportContinuation(metrics: ExactContinuationMetrics) {
        settledTarget = true
        observer?.observeContinuation(metrics)
    }
    fun stopped(): Boolean = cancellation().also {
        if (it) {
            pairing?.stopObserved = true
            (observer as? LpClaimObservation)?.refuse("CANCELLED")
        }
    }
    val certificationStarted = refinement?.let { TimeSource.Monotonic.markNow() }
    if (!model.finiteExactInput()) {
        (observer as? LpClaimObservation)?.refuse("UNSUPPORTED_INPUT")
        return CertifiedLpResult(null, null, null, null, null, false, { null })
    }
    val state = model.exactState
    var earlyContinuation: LpContinuationVerification? = null
    var earlyWitness: ExactLpWitness? = null
    fun continuationTarget(): LpContinuationTarget = capturedTarget ?: captureContinuationTarget(
        model,
        solver,
        result,
        continuationGrant(),
        cancellation,
        continuationCache,
    ).also { capturedTarget = it }
    fun continueExact(site: LpContinuationSite): LpContinuationVerification = continueExactLp(
        model,
        continuationTarget().basis,
        continuationCache,
        cancellation,
        continuationGrant(),
        fullEffort = fullContinuation,
        targetMetrics = continuationTarget().metrics,
        allowStrict = feasibleOnly,
    ).also {
        pairing?.observe(it, site, result != null)
        reportContinuation(it.metrics)
    }
    if (state != null) {
        if (stopped()) return CertifiedLpResult(null, null, null, null, null, false, { null })
        certifyBoundConflict(state, cancellation, policy, observer, claim)?.let { return it }
        if (result != null && (solver.solvedExactState !== state || result.exactState !== state)) {
            (observer as? LpClaimObservation)?.refuse("UNSUPPORTED_SCOPE")
            return CertifiedLpResult(null, null, null, null, null, false, { null })
        }
        val remembered = counterResults?.read(model, policy)
        val belowTarget = claim == LpClaim.BOUND && boundTarget != null &&
            remembered?.bound?.let { it.value < boundTarget } == true
        if (remembered != null && claim.satisfiedBy(remembered) && !belowTarget && !stopped()) {
            return CertifiedLpResult(result, remembered.bound, remembered.witness, null, null,
                model.hasIntegralObjective(), { null }, certificationReused = true)
        }
        if (result != null && claim == LpClaim.BOUND) {
            val direct = remembered?.bound
                ?: certifyLpBound(model, result.duals, observer, policy, cancellation, tuning)
                ?: (solver as? ComponentLpSolverCapability)?.exactBound(observer, policy)
            val targeted = certifyLpBoundAtTarget(
                model, result, direct, boundTarget, reconstructionGrant(), cancellation, observer, policy, tuning,
            )
            val checked = if (targeted == null && allowBoundReconstruction && !stopped()) {
                certifyLpBoundOnly(
                    model, result.duals, reconstructionGrant(), cancellation,
                    observer, policy, result.basis, tuning,
                )
            } else
                null
            val certified = CertifiedLpResult(result, targeted ?: checked?.bound, remembered?.witness, null, null,
                model.hasIntegralObjective(), { null }, reconstruction = checked?.metrics)
            if (!stopped()) counterResults?.remember(model, certified, policy)
            return if (stopped()) CertifiedLpResult(null, null, null, null, null, false, { null }) else certified
        }
        if (continueFeasibility && solver.solvedExactState !== state &&
            (
                refinement?.source?.state !== state ||
                    (solver.recessionDirection == null && continuationTarget().basis != null)
                )
        ) {
            val continued = continueExact(LpContinuationSite.EARLY)
            val accepted = policy.acceptNullable(LpCertifier.RATIONAL, continued.takeIf { it.metrics.success })
            val point = accepted?.witness?.let { policy.acceptNullable(LpCertifier.EXACT_BASIS, it) }
            val refutation = accepted?.conflict?.let { policy.acceptNullable(LpCertifier.EXACT_FARKAS, it) }
            val boxedObjective = (0 until state.model.numVars).all { j ->
                val column = state.model.column(j)
                when (state.model.objective.cost(j).value.signum()) {
                    1 -> column.bounds.lower != null
                    -1 -> column.bounds.upper != null
                    else -> true
                }
            }
            if ((continued.metrics.success && (point == null || boxedObjective)) ||
                refinement?.source?.state !== state
            ) {
                val constantBound = if (!meteredProofs && continued.conflict == null && !stopped() &&
                    (0 until model.numVars).all { model.exactCost(it).isZero }
                ) {
                    certifyLpBound(
                        model, DoubleArray(model.m), observer, policy, cancellation, tuning,
                    ).takeUnless { stopped() }
                } else {
                    null
                }
                return CertifiedLpResult(
                    null, constantBound, point, null, refutation, model.hasIntegralObjective(), { null },
                    conflictSupport = continued.support.takeIf { refutation != null }, continuation = continued.metrics,
                )
            }
            earlyContinuation = continued
            earlyWitness = point
        }
    }
    val remembered = counterResults?.read(model, policy)
    val component = solver as? ComponentLpSolverCapability
    val direct = result?.takeUnless {
        meteredProofs || claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION
    }
    var bound = direct
        ?.let { certifyLpBound(model, it.duals, observer, policy, cancellation, tuning) }
        ?: direct?.let { component?.exactBound(observer, policy) }
        ?: remembered?.bound
    var witness = remembered?.witness ?: earlyWitness
    var ray: LongArray? = null
    var conflict: BigRationalConflict? = null
    var checkedStateFarkas: CheckedStateFarkas? = null
    var reconstruction: ReconstructedCertificate? = null
    var exactBasis: ExactBasisVerification? = null
    var continued: LpContinuationVerification? = earlyContinuation
    var refined: LpRefinementResult? = null
    // Both refinement calls a node can make, so the reported work is what certification spent.
    var refinementMetrics: LpRefinementMetrics? = null
    var pointRecovery: ExactPointRecovery? = null
    var numericalWitness = earlyContinuation?.witness ?: witness
    var numericalBound = bound
    var numericalConflict: BigRationalConflict? = null
    var withheldWitness = false
    var withheldBound = false
    var withheldConflict = false
    var pointAttempted = false
    // A second, seeded refinement is charged only the direct work done since the first.
    var chargedWork = 0L
    var chargedAllocation = 0L
    var chargedElapsed = Duration.ZERO
    fun directElapsed(): Duration =
        (certificationStarted?.elapsedNow() ?: Duration.ZERO) - (pointRecovery?.elapsed ?: Duration.ZERO)
    var skipStrictBasisCheck = false
    fun keepPoint(point: ExactLpWitness?) {
        val current = witness
        if (point != null && (current == null || point.objective < current.objective)) witness = point
    }
    fun keepBound(stronger: CertifiedLpBound?) {
        val current = bound
        if (stronger != null && (current == null || stronger.value > current.value)) bound = stronger
    }
    fun rejectSingularBasis(rejected: Basis) {
        if (continueFeasibility) continuationTarget()
        solver.rejectSingularBasis(model, rejected)
    }
    fun refine() {
        if (refinement == null || state == null || stopped()) return
        if (result == null && continueFeasibility) {
            val decline = continuationTarget().metrics.decline
            if (decline != null && decline != ContinuationDecline.NO_BASIS) return
        }
        val directWork = (reconstruction?.metrics?.work ?: 0L) + (exactBasis?.metrics?.work ?: 0L) +
            (capturedTarget?.metrics?.work ?: 0L)
        val directAllocation = (reconstruction?.metrics?.allocation ?: 0L) +
            (exactBasis?.metrics?.allocation ?: 0L) + (capturedTarget?.metrics?.allocation ?: 0L)
        val recovered = refineLp(
            model, refinement, result?.primal, result?.duals,
            result?.basis ?: if (continueFeasibility) continuationTarget().basis else null,
            numericalWitness, cancellation,
            directWork = (directWork - chargedWork).coerceAtLeast(0L),
            directAllocation = (directAllocation - chargedAllocation).coerceAtLeast(0L),
            needPoint = numericalWitness == null, direction = solver.recessionDirection,
            directElapsed = (directElapsed() - chargedElapsed).coerceAtLeast(Duration.ZERO),
            reconstructInitial = reconstruction == null,
            preferBasis = result != null && policy === ProductionLpCertificationPolicy,
            preferredBasisCache = solver.exactBasisCache.takeIf {
                result != null && policy === ProductionLpCertificationPolicy
            },
            additionalSourceWork = pointRecovery?.work ?: 0L,
            diagnostic = pairing?.newRefinement(result != null && policy === ProductionLpCertificationPolicy),
            claim = claim,
            grant = remainingGrant(),
            tuning = tuning,
            skipStrictBasisCheck = skipStrictBasisCheck,
        )
        refined = recovered
        refinementMetrics = refinementMetrics?.plus(recovered.metrics) ?: recovered.metrics
        pairing?.refinement = refinementMetrics
        chargedWork = directWork
        chargedAllocation = directAllocation
        chargedElapsed = directElapsed()
        recovered.sourceSingularBasis?.let { rejected ->
            (observer as? LpClaimObservation)?.refuse("SINGULAR")
            rejectSingularBasis(rejected)
        }
        observer?.observe(
            LpCertifier.RATIONAL,
            recovered.witness != null || recovered.bound != null ||
                recovered.conflict != null || recovered.unboundedness != null,
            LpCertifierCost.Metered(recovered.metrics.work, recovered.metrics.allocation),
        )
        numericalWitness = numericalWitness ?: recovered.witness
        numericalBound = recovered.bound ?: numericalBound
        numericalConflict = numericalConflict ?: recovered.conflict
        if (!withheldWitness && recovered.witness != null) {
            val point = policy.acceptNullable(LpCertifier.RATIONAL, recovered.witness)?.let {
                if (recovered.witnessUsesBasis) policy.acceptNullable(LpCertifier.EXACT_BASIS, it) else it
            }
            withheldWitness = point == null
            keepPoint(point)
        }
        if (!withheldBound && recovered.bound != null) {
            val stronger = policy.acceptNullable(LpCertifier.RATIONAL, recovered.bound)?.let {
                if (recovered.boundUsesBasis) policy.acceptNullable(LpCertifier.EXACT_BASIS, it) else it
            }
            withheldBound = stronger == null
            keepBound(stronger)
        }
        if (!withheldConflict && recovered.conflict != null && numericalWitness == null) {
            conflict = policy.acceptNullable(LpCertifier.RATIONAL, recovered.conflict)?.let {
                policy.acceptNullable(LpCertifier.EXACT_FARKAS, it)
            }?.let {
                if (recovered.conflictUsesBasis) policy.acceptNullable(LpCertifier.EXACT_BASIS, it) else it
            }
            withheldConflict = conflict == null
        }
    }
    if (result != null && claim.needsMore(bound, witness) && !stopped()) {
        reconstruction = reconstructCertificate(
            model,
            result.primal,
            result.duals.takeUnless { claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION },
            result.basis,
            cancellation = cancellation,
            claim = claim,
            limits = reconstructionGrant(),
            tuning = tuning,
        )
        observer?.observe(
            LpCertifier.RATIONAL,
            reconstruction.witness != null || reconstruction.bound != null,
            LpCertifierCost.Metered(reconstruction.metrics.work, reconstruction.metrics.allocation),
        )
        numericalWitness = reconstruction.witness ?: numericalWitness
        numericalBound = reconstruction.bound ?: numericalBound
        keepPoint(policy.acceptNullable(LpCertifier.RATIONAL, reconstruction.witness))
        keepBound(policy.acceptNullable(LpCertifier.RATIONAL, reconstruction.bound))
    }
    if (!meteredProofs && result != null && witness == null && !stopped()) {
        witness = component?.exactWitness(observer, policy, cancellation)
        numericalWitness = witness ?: numericalWitness
    }
    val strictEndpointRejected = reconstruction?.pointRejection?.isStrictEndpoint == true
    if (!meteredProofs && result != null && numericalWitness == null && refinement != null &&
        !strictEndpointRejected &&
        (model.m > refinement.limits.maxBasisDimension ||
            (sparsePointRecovery && model.m > tuning.sparsePointRecoveryMinRows)) &&
        policy === ProductionLpCertificationPolicy && !stopped()
    ) {
        pointAttempted = true
        val ordinaryScans = LpScanCount(model)
        val ordinary = exactPointWitness(
            model,
            result.primal,
            observer.takeUnless { sparsePointRecovery },
            ordinaryScans,
            tuning,
        )
        val point = if (ordinary != null || !sparsePointRecovery) {
            if (sparsePointRecovery) observer?.observe(LpCertifier.EXACT_POINT, true, ordinaryScans.cost())
            ordinary
        } else {
            val recovered = recoverExactPointWitness(
                model,
                result.primal,
                refinement,
                cancellation,
                observer,
                tuning,
            )
            observer?.observePhase(LpPhaseMetrics(
                LpSolvePhase.EXACT_POINT_RECOVERY, recovered.decline?.name ?: "WITNESS",
                recovered.elapsed.inWholeNanoseconds, work = recovered.work, steps = recovered.repairs,
            ))
            pointRecovery = recovered
            recovered.witness
        }
        numericalWitness = point
        witness = policy.acceptNullable(LpCertifier.EXACT_POINT, point)
    }
    val strictBasisBackoff = strictEndpointBasisBackoff?.takeIf {
        feasibleOnly && result != null && policy === ProductionLpCertificationPolicy
    }
    if (strictBasisBackoff != null && strictEndpointRejected &&
        !strictBasisBackoff.shouldAttempt()
    ) {
        skipStrictBasisCheck = true
    }
    // On strict-endpoint feasibility queries, a retained exact continuation tableau settles the current query and
    // stays reusable across subsequent bound edits, avoiding repeated throwaway auxiliary strict-margin LPs.
    val preferStrictContinuation = claim == LpClaim.FEASIBLE_COMPLETION && continueFeasibility && state != null &&
        result != null && policy === ProductionLpCertificationPolicy && strictEndpointRejected &&
        continuationGrant().admitsDimensions(model)
    fun checkSourceExactBasis() {
        val checked = verifyExactBasis(
            model,
            requireNotNull(result).basis,
            cache = solver.exactBasisCache ?: ExactBasisCache(),
            cancellation = cancellation,
            observer = observer,
            primalOnly = feasibleOnly,
            limits = basisGrant(),
        )
        exactBasis = checked
        if (checked.singularRank != null) rejectSingularBasis(result.basis)
        numericalWitness = checked.witness ?: numericalWitness
        numericalBound = checked.bound ?: numericalBound
        keepPoint(if (withheldWitness) null else policy.acceptNullable(LpCertifier.EXACT_BASIS, checked.witness))
        val basisBound = if (withheldBound) null else policy.acceptNullable(LpCertifier.EXACT_BASIS, checked.bound)
        keepBound(policy.acceptNullable(LpCertifier.RATIONAL, basisBound))
    }
    if (preferStrictContinuation && !skipStrictBasisCheck && claim.needsMore(bound, witness) && !stopped()) {
        checkSourceExactBasis()
    }
    if (preferStrictContinuation && continued == null && witness == null && !withheldWitness && !withheldConflict &&
        ray == null && conflict == null && !stopped()
    ) {
        continued = continueExact(LpContinuationSite.LATE)
        observer?.observe(LpCertifier.RATIONAL, continued.metrics.success, LpCertifierCost.Reported)
        numericalWitness = continued.witness ?: numericalWitness
        numericalConflict = continued.conflict ?: numericalConflict
        val accepted = policy.acceptNullable(LpCertifier.RATIONAL, continued.takeIf { it.metrics.success })
        witness = accepted?.witness?.let { policy.acceptNullable(LpCertifier.EXACT_BASIS, it) } ?: witness
        conflict = accepted?.conflict?.let { policy.acceptNullable(LpCertifier.EXACT_FARKAS, it) } ?: conflict
    }
    if (result != null && conflict == null && !withheldConflict &&
        claim.needsMore(numericalBound, numericalWitness) && !stopped()
    ) {
        refine()
    }
    val sourceBasisUnchecked = exactBasis == null &&
        (refined == null || (!refined.sourceBasisChecked && refined.sourceSingularBasis == null))
    if (result != null && sourceBasisUnchecked && conflict == null && !withheldConflict && !skipStrictBasisCheck &&
        claim.needsMore(bound, witness) && !stopped()
    ) {
        checkSourceExactBasis()
    }
    if (strictBasisBackoff != null && !stopped()) {
        val basisWitness = (refined?.witnessUsesBasis == true && refined.witness != null) || exactBasis?.witness != null
        val basisRejection = exactBasis?.pointRejection ?: refined?.sourceBasisPointRejection
        when {
            skipStrictBasisCheck -> strictBasisBackoff.recordSkipped()
            basisWitness -> strictBasisBackoff.recordAccepted()
            basisRejection?.isStrictEndpoint == true -> strictBasisBackoff.recordDeclined()
        }
    }
    if (!meteredProofs && result != null && witness == null && !pointAttempted && !strictEndpointRejected &&
        !withheldWitness && conflict == null && !withheldConflict && !stopped()
    ) {
        val point = exactPointWitness(model, result.primal, observer, tuning = tuning)
        numericalWitness = point ?: numericalWitness
        witness = policy.acceptNullable(LpCertifier.EXACT_POINT, point)
    }
    // An independently checked point refutes infeasibility; rejecting a ray candidate does not.
    if (!meteredProofs && result == null && numericalWitness == null) {
        if (state != null) {
            val scans = LpScanCount(model)
            val meter = ReconstructionMeter(reconstructionGrant(), cancellation)
            checkedStateFarkas = solver.infeasibleRay?.let { exactStateConflict(model, it, scans, meter, tuning) }
            numericalConflict = checkedStateFarkas?.conflict
            val scanned = scans.cost()
            observer?.observe(LpCertifier.EXACT_FARKAS, numericalConflict != null,
                scanned.copy(work = saturatedAdd(scanned.work, meter.spentWork)))
            conflict = policy.acceptNullable(LpCertifier.EXACT_FARKAS, numericalConflict)
        } else {
            ray = solver.infeasibleRay?.let {
                policy.acceptNullable(
                    LpCertifier.EXACT_FARKAS,
                    certifyLpFarkas(
                        model,
                        it,
                        observer = observer,
                        tuning = tuning,
                    ),
                )
            }
        }
    }
    if (result == null && numericalWitness == null && ray == null && conflict == null &&
        !stopped()
    ) {
        solver.infeasibleRay?.let { candidate ->
            reconstruction = reconstructCertificate(
                model, ray = candidate, cancellation = cancellation,
                limits = reconstructionGrant(), tuning = tuning,
            )
            observer?.observe(
                LpCertifier.RATIONAL,
                reconstruction.conflict != null,
                LpCertifierCost.Metered(reconstruction.metrics.work, reconstruction.metrics.allocation),
            )
            numericalConflict = reconstruction.conflict
            conflict = policy.acceptNullable(LpCertifier.RATIONAL, reconstruction.conflict)
        }
    }
    if (result == null && numericalWitness == null && ray == null && conflict == null &&
        !stopped()
    ) {
        solver.infeasibleBasis?.let { basis ->
            val checked = verifyExactBasis(
                model,
                basis,
                rayRow = solver.infeasibleRow,
                cache = solver.exactBasisCache ?: ExactBasisCache(),
                cancellation = cancellation,
                observer = observer,
                limits = basisGrant(),
            )
            exactBasis = checked
            if (checked.singularRank != null) rejectSingularBasis(basis)
            numericalConflict = checked.conflict
            conflict = if (withheldConflict) null else policy.acceptNullable(LpCertifier.EXACT_FARKAS, checked.conflict)
            if (conflict != null && state == null) ray = checked.integerRay
        }
    }
    if (result == null &&
        (if (claim == LpClaim.ATTAINED_OPTIMUM)
            numericalWitness == null || numericalBound == null
        else
            claim.needsMore(numericalBound, numericalWitness)) &&
        ray == null && numericalConflict == null && conflict == null && !stopped()
    ) {
        refine()
    }
    if (continueFeasibility && continued == null && witness == null && !withheldWitness && !withheldConflict &&
        ray == null && conflict == null && (state != null || result == null || model.hasContinuous)
    ) {
        continued = continueExact(LpContinuationSite.LATE)
        observer?.observe(LpCertifier.RATIONAL, continued.metrics.success, LpCertifierCost.Reported)
        numericalWitness = continued.witness
        numericalConflict = continued.conflict
        val accepted = policy.acceptNullable(LpCertifier.RATIONAL, continued.takeIf { it.metrics.success })
        witness = accepted?.witness?.let { policy.acceptNullable(LpCertifier.EXACT_BASIS, it) }
        conflict = accepted?.conflict?.let { policy.acceptNullable(LpCertifier.EXACT_FARKAS, it) }
        // Continuation proves feasibility only. Its point, found after refinement ran without one, seeds the
        // refinement that can prove the optimum.
        if (claim == LpClaim.ATTAINED_OPTIMUM && witness?.let { bound?.value != it.objective } == true && !stopped()) {
            refine()
        }
    }
    if (continued == null) {
        capturedTarget?.let { reportContinuation(it.metrics) }
    }
    if (!meteredProofs && (claim == LpClaim.FEASIBLE_COMPLETION || claim == LpClaim.CONTRADICTION) &&
        witness != null && bound == null && ray == null && conflict == null &&
        (0 until model.numVars).all { model.exactCost(it).isZero } && !stopped()
    ) {
        bound = certifyLpBound(model, DoubleArray(model.m), observer, policy, tuning = tuning)
            .takeUnless { stopped() }
    }
    if ((numericalWitness != null && witness == null) || (numericalBound != null && bound == null) ||
        (numericalConflict != null && conflict == null)
    ) {
        (observer as? LpClaimObservation)?.refuse("POLICY_REFUSED")
    }
    if (ray != null || conflict != null) bound = null
    val unboundedness = if (claim == LpClaim.ATTAINED_OPTIMUM && bound == null && witness != null &&
        !withheldWitness
    ) {
        if (refined?.unboundedness != null) {
            policy.acceptNullable(LpCertifier.RATIONAL, refined.unboundedness)?.let {
                if (refined.unboundednessUsesBasis) policy.acceptNullable(LpCertifier.EXACT_BASIS, it) else it
            }
        } else if (!meteredProofs) {
            solver.recessionDirection?.let { direction ->
                policy.acceptNullable(
                    LpCertifier.EXACT_POINT,
                    checkedLpUnboundedness(model, requireNotNull(witness), direction),
                )
            }
        } else null
    } else {
        null
    }
    if (refined != null && stopped()) {
        return CertifiedLpResult(
            null,
            null,
            null,
            null,
            null,
            false,
            { null },
            refinement = refinementMetrics,
        )
    }
    val certified = CertifiedLpResult(
        result,
        bound,
        witness,
        ray,
        conflict,
        model.hasIntegralObjective(),
        // The remembered copy carries no safe bound; the returned result evaluates it lazily from a frozen snapshot.
        safeBound = { null },
    )
    counterResults?.remember(model, certified, policy)
    return CertifiedLpResult(
        result,
        bound,
        witness,
        ray,
        conflict,
        model.hasIntegralObjective(),
        safeBound = result?.let {
            val snapshot = if (state != null) {
                state.toWorkingModel()
            } else {
                LpCapturedModel.captureOrNull(
                    model,
                )?.toModel()
            }
            val duals = it.duals.copyOf()
            val compute: () -> Double? = {
                snapshot?.let { frozen ->
                    policy.acceptNullable(LpCertifier.SAFE_OBJECTIVE, safeObjectiveLowerBound(frozen, duals))
                }
            }
            compute
        } ?: { null },
        unboundedness = unboundedness,
        refinement = refinementMetrics,
        reconstruction = reconstruction?.metrics,
        basisVerification = exactBasis?.metrics,
        continuation = continued?.metrics ?: capturedTarget?.metrics,
        exactPoint = pointRecovery,
        conflictSupport =
        refined?.support?.takeIf { conflict === refined.conflict }
            ?: continued?.support?.takeIf { conflict === continued.conflict }
            ?: exactBasis?.conflictSupport?.takeIf { conflict === exactBasis.conflict }
            ?: reconstruction?.conflictSupport?.takeIf { conflict === reconstruction.conflict }
            ?: checkedStateFarkas?.takeIf { conflict === it.conflict }?.support()
            ?: conflict?.let(model::exactConflictSupport),
    )
}
