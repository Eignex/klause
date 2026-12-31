package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.BigRationalConflict
import com.eignex.klause.util.ExecutionControl

@InternalKlauseApi
enum class LpRootGuidancePhase { PREPARATION, FLOAT, CERTIFICATE, COMPLETE }

@InternalKlauseApi
class LpRootGuidance(
    primal: DoubleArray?,
    val bound: CertifiedLpBound?,
    val phase: LpRootGuidancePhase,
    val paused: Boolean,
    val termination: LpFloatTermination?,
    val certificateMetrics: ReconstructionMetrics? = null,
    val maxLuFill: Double? = null,
    val maxLuDensity: Double? = null,
    val conflict: BigRationalConflict? = null,
    val conflictSupport: LpExactSupport? = null,
    val probeBasis: Basis? = null,
) {
    private val values = primal?.copyOf()
    val primal: DoubleArray? get() = values?.copyOf()
}

// The caller owns the scoped source session and maps heuristic coordinates back to its source.
@InternalKlauseApi
fun LpScopedSolver.advanceRootGuidance(
    quantum: Long,
    allowance: LpFloatAllowance?,
    certificateLimits: ReconstructionLimits? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    observer: LpCertificationObserver? = null,
    policy: LpCertificationPolicy = proofPolicy,
    certificateFunding: (() -> LpCertificationGrant)? = null,
): LpRootGuidance {
    val token = cancellation or this.cancellation
    val attempt = advanceFloat(quantum, allowance, token, retainFundingStop = true)
    fun certificateLimitsFor(model: LpModel): ReconstructionLimits {
        if (certificateLimits != null) return certificateLimits
        val grant = certificateFunding?.invoke()
        val work = grant?.work ?: solveCertificationWork(allowance?.work ?: 0L, lastMetrics.workOps, token)
        return ReconstructionLimits(maxAttempts = 1).sizedFor(model, work, grant?.allocation)
    }
    val result = attempt?.second
    if (attempt != null && result == null && !token() &&
        lastFloatTermination == LpFloatTermination.INFEASIBLE_CANDIDATE
    ) {
        val ray = attempt.first.infeasibleRay
        if (ray != null) {
            val currentModel = requireNotNull(state.ownerWorkingModel())
            val checked = certifyLpConflictOnly(currentModel, ray,
                certificateLimitsFor(currentModel), token, observer, policy)
            val conflict = checked.conflict.takeUnless { token() }
            return LpRootGuidance(null, null,
                if (conflict != null) LpRootGuidancePhase.COMPLETE else LpRootGuidancePhase.CERTIFICATE,
                false, lastFloatTermination, checked.metrics, conflict = conflict,
                conflictSupport = checked.conflictSupport.takeIf { conflict != null })
        }
    }
    if (result == null || token()) {
        return LpRootGuidance(null, null,
            if (lastFloatTermination == null && !floatPaused) LpRootGuidancePhase.PREPARATION
            else LpRootGuidancePhase.FLOAT, floatPaused && !floatFundingStopped, lastFloatTermination)
    }
    val point = result.primal.takeIf { it.size == state.model.n && it.all(Double::isFinite) }
    val currentModel = requireNotNull(state.ownerWorkingModel())
    val checked = certifyLpBoundOnly(
        currentModel, result.duals, certificateLimitsFor(currentModel), token, observer, policy,
        basis = result.basis,
    )
    if (token()) return LpRootGuidance(null, null, LpRootGuidancePhase.CERTIFICATE, false,
        lastFloatTermination, checked.metrics)
    val phase = when {
        !result.optimal -> LpRootGuidancePhase.FLOAT
        checked.bound == null -> LpRootGuidancePhase.CERTIFICATE
        else -> LpRootGuidancePhase.COMPLETE
    }
    return LpRootGuidance(point, checked.bound, phase, false, lastFloatTermination,
        checked.metrics, result.luMaxFill, result.luMaxDensity, probeBasis = result.basis)
}
