package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.compareTo
import com.eignex.util.numbers.plus
import com.eignex.util.numbers.unaryMinus

@InternalKlauseApi
class LpCertificationSession(private val context: LpSolveContext, private val pricing: LpPricingOptions) :
    AutoCloseable {
    private val continuation = LpExactContinuationCache()
    private val checked = LpCounterResults()
    private var anchor: LpScopedSolver? = null

    @Suppress("LongParameterList")
    fun certify(
        model: LpModel,
        solver: LpSolver,
        result: FloatLpResult?,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        counterResults: LpCounterResults?,
        refinementLimits: LpRefinementLimits? = null,
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        acceptFloatInfeasibility: Boolean = false,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        workLimit: Long = 0L,
        citeFloatInfeasibility: Boolean = true,
    ): CertifiedLpResult = observedClaim(claim, observer) { observation ->
        if (context.numericalDeductions && acceptFloatInfeasibility) {
            numericalLpRefutation(
                model, solver, result, cancellation, observation, context.feasibilityTolerance, context.tuning,
                citeRay = citeFloatInfeasibility,
            )?.let { return@observedClaim it }
        }
        if (context.numericalDeductions) {
            if (floatAccept != null &&
                (claim == LpClaim.ATTAINED_OPTIMUM || claim == LpClaim.FEASIBLE_COMPLETION)
            ) {
                acceptFloat(result, cancellation, observation, floatAccept)?.let { float ->
                    return@observedClaim CertifiedLpResult(float, null, null, null, null, false, { null },
                        floatOptimum = float)
                }
            }
            val unbounded = if (claim == LpClaim.ATTAINED_OPTIMUM && acceptFloatInfeasibility && floatAccept != null) {
                numericalLpUnboundedness(model, solver, result, floatAccept, cancellation, observation)
            } else null
            return@observedClaim unbounded ?: CertifiedLpResult(null, null, null, null, null, false, { null })
        }
        val ladderTimer = LpPhaseTimer(observation, LpSolvePhase.EXACT_LADDER)
        val certWork = solveCertificationWork(workLimit, solver.lastMetrics.workOps, cancellation)
        val state = model.exactState
        val refinement = if (claim != LpClaim.BOUND &&
            state != null && solver !is ComponentLpSolverCapability && !cancellation()
        ) {
            val previous = anchor
            val current = if (previous != null && previous.adopt(state, cancellation)) {
                previous
            } else {
                anchor = null
                previous?.close()
                LpScopedSolver(state, context = context, pricing = pricing).also { anchor = it }
            }
            LpRefinementRequest(
                current,
                current.refinementCache,
                refinementLimits ?: context.refinementLimits(certWork),
                sourceWorkLimit = workLimit,
                sourceSolve = solver.lastMetrics,
            )
        } else {
            null
        }
        val certified = certifyLpResult(
            model, solver, result, cancellation, observation, context.certificationPolicy,
            counterResults ?: checked, continuationCache = continuation, refinement = refinement,
            continuationLimits = continuationLimits.fundedFor(certWork, cache = continuation),
            sparsePointRecovery = context.sparsePointRecovery, claim = claim,
            reconstructionLimits = context.reconstructionLimits(model, certWork),
            basisLimits = context.basisLimits.fundedFor(certWork),
            tuning = context.tuning,
        )
        ladderTimer.finish(certified.verdict.name)
        certified
    }

    // The float acceptance step alone: a refused or non-optimal point decides nothing and starts no exact work. The
    // engine's optimality on its scaled model makes a float optimum the optimum under numerical deductions, and
    // `floatAccept` decides its point. Exact deductions take no float optimum.
    fun acceptFloat(
        result: FloatLpResult?,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        floatAccept: (FloatLpResult) -> Boolean,
    ): FloatLpResult? {
        if (!context.numericalDeductions || result == null || !result.optimal || cancellation()) return null
        val timer = LpPhaseTimer(observer, LpSolvePhase.FLOAT_ACCEPTANCE)
        val float = result.takeIf(floatAccept)
        timer.finish(if (float != null) "ACCEPTED" else "REFUSED")
        return float
    }

    override fun close() {
        val previous = anchor
        anchor = null
        continuation.clear()
        checked.declineStorage()
        previous?.close()
    }
}

private inline fun observedClaim(
    claim: LpClaim,
    observer: LpCertificationObserver?,
    certify: (LpClaimObservation?) -> CertifiedLpResult,
): CertifiedLpResult {
    val observation = observer?.let { LpClaimObservation(claim, it) }
    return certify(observation).also { observation?.finish(it, it.certificationReused) }
}

// Under numerical deductions an LP the engine declares infeasible under its own scaled tolerances is infeasible, as
// `acceptFloat` takes its optimality. The engine's `ray` is cited only when its integral fold refutes the box alone,
// the form a learned clause may cite; otherwise the empty ray refutes without a citable combination. Null only when
// `cancellation` stops the fold.
@InternalKlauseApi
fun numericalRefutationRay(
    model: LpModel,
    ray: DoubleArray,
    cancellation: ExecutionControl = ExecutionControl.Never,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
): LongArray? {
    val cited = floatFarkasRay(model, ray, cancellation, feasibilityTolerance, tuning, citeOnly = true)
    return if (cancellation()) null else cited ?: LongArray(0)
}

@Suppress("LongParameterList")
@InternalKlauseApi
fun numericalLpRefutation(
    model: LpModel,
    solver: LpSolver,
    result: FloatLpResult?,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
    feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
    citeRay: Boolean = true,
): CertifiedLpResult? {
    if (cancellation()) return CertifiedLpResult(null, null, null, null, null, false, { null })
    if (result != null || (model.exactState != null && solver.solvedExactState !== model.exactState)) return null
    val ray = solver.infeasibleRay ?: return null
    val timer = LpPhaseTimer(observer, LpSolvePhase.FLOAT_REFUTATION)
    val refutation = if (citeRay) {
        numericalRefutationRay(model, ray, cancellation, feasibilityTolerance, tuning)
    } else {
        LongArray(0)
    }
    timer.finish(if (refutation == null) "CANCELLED" else "ACCEPTED")
    return CertifiedLpResult(null, null, null, null, null, false, { null }, floatInfeasibility = refutation)
}

// Under numerical deductions an LP the engine stops on as unbounded under its own scaled tolerances is unbounded, as
// `LpCertificationSession.acceptFloat` takes its optimality. The engine's iterate must pass `floatAccept` like a float
// optimum, and its ray is checked against the box, every active model row, and the objective by `floatRecedes`. Null
// when the solve did not stop on an unbounded candidate or either check refuses.
@InternalKlauseApi
fun numericalLpUnboundedness(
    model: LpModel,
    solver: LpSolver,
    result: FloatLpResult?,
    floatAccept: (FloatLpResult) -> Boolean,
    cancellation: ExecutionControl,
    observer: LpCertificationObserver?,
): CertifiedLpResult? {
    if (result != null || solver.lastTermination != LpFloatTermination.UNBOUNDED_CANDIDATE || cancellation()) {
        return null
    }
    if (model.exactState != null && solver.solvedExactState !== model.exactState) return null
    val recession = solver.floatRecession ?: return null
    val timer = LpPhaseTimer(observer, LpSolvePhase.FLOAT_RECESSION)
    val accepted = floatRecedes(model, recession.direction) && floatAccept(recession.point) && !cancellation()
    timer.finish(if (accepted) "ACCEPTED" else "REFUSED")
    return if (accepted) {
        CertifiedLpResult(null, null, null, null, null, false, { null }, floatUnboundedness = recession)
    } else null
}
