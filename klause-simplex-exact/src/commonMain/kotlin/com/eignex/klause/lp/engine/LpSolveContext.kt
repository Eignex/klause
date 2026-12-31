package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import kotlin.jvm.JvmOverloads

// Per-solve or per-consumer LP dependencies. Production callers share no mutable override.
@InternalKlauseApi
data class LpSolveContext(
    override val engineFactory: LpEngineFactory = ProductionLpEngineFactory,
    val certificationPolicy: LpCertificationPolicy = ProductionLpCertificationPolicy,
    val sparsePointRecovery: Boolean = false,
    override val onQuery: ((LpQueryObservation) -> Unit)? = null,
    // Deductions consume float results within tolerances. The finite pipeline selects this mode from source semantics.
    override val numericalDeductions: Boolean = false,
    // Primal feasibility tolerance driving the float simplex and tolerance-coupled LP deductions.
    override val feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
    val refinementLimits: LpRefinementLimits? = null,
    val exactContinuationLimits: ExactContinuationLimits? = null,
    val reconstructionLimits: ReconstructionLimits? = null,
    val basisLimits: ExactBasisLimits = ExactBasisLimits(),
    override val tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
) : LpFloatSolveContext(engineFactory, onQuery, numericalDeductions, feasibilityTolerance, tuning) {
    val continuationLimits get() = exactContinuationLimits ?: ExactContinuationLimits()

    fun refinementLimits(
        work: Long? = null,
        allocation: Long? = null,
    ): LpRefinementLimits = refinementLimits ?: LpRefinementLimits().fundedFor(work, allocation)

    fun reconstructionLimits(
        model: LpModel,
        work: Long? = null,
        allocation: Long? = null,
    ): ReconstructionLimits = reconstructionLimits ?: ReconstructionLimits().sizedFor(model, work, allocation)

    @InternalKlauseApi
    companion object {
        val Production = LpSolveContext()

        // Bench profiles look up the form without optional arguments by reflection.
        @JvmOverloads
        fun finite(
            numerical: Boolean,
            feasibilityTolerance: Double = SIMPLEX_FEASIBILITY_TOLERANCE,
            tuning: LpEngineTuning = LpEngineTuning.DEFAULT,
        ): LpSolveContext = if (numerical) {
            LpSolveContext(
                numericalDeductions = true,
                feasibilityTolerance = simplexToleranceFor(feasibilityTolerance),
                tuning = tuning,
            )
        } else if (tuning == LpEngineTuning.DEFAULT) {
            Production
        } else {
            Production.copy(tuning = tuning)
        }
    }
}
