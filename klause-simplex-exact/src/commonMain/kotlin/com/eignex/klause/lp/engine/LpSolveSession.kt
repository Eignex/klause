package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.cleanupOnFailure
import com.eignex.klause.util.orFailureOf
import com.eignex.klause.util.runFinally
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep

@InternalKlauseApi
class LpSolveSession(
    val context: LpSolveContext = LpSolveContext.Production,
    val pricing: LpPricingOptions = LpPricingOptions(),
    private val componentSplit: Boolean = true,
) : AutoCloseable {
    private var solver: RetainedLpSolver? = null
    private var certification = LpCertificationSession(context, pricing)
    private var closed = false
    private var activeSolve: WorkCursor<*>? = null

    @Suppress("LongParameterList")
    fun openSolve(
        model: LpModel,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workLimit: Long = 0L,
        observer: LpCertificationObserver? = null,
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        acceptFloatInfeasibility: Boolean = false,
        counterResults: LpCounterResults? = null,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        citeFloatInfeasibility: Boolean = true,
    ): WorkCursor<CertifiedLpResult> = openQuery(
        model, cancellation, workLimit, observer, ::cancelledResult,
    ) { current, result ->
        if (cancellation()) return@openQuery cancelledResult()
        checkpoint(current.lastMetrics.workOps)
        if (cancellation()) return@openQuery cancelledResult()
        certification.certify(model, current, result, cancellation, observer, counterResults,
            floatAccept = floatAccept, claim = claim,
            acceptFloatInfeasibility = acceptFloatInfeasibility,
            refinementLimits = refinementLimits, continuationLimits = continuationLimits,
            workLimit = workLimit, citeFloatInfeasibility = citeFloatInfeasibility)
    }

    // A refused float optimum starts no exact work.
    fun openSolveFloat(
        model: LpModel,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        floatAccept: (FloatLpResult) -> Boolean,
    ): WorkCursor<FloatLpResult?> = openQuery(model, cancellation, 0L, observer, { null }) { current, result ->
        checkpoint(current.lastMetrics.workOps)
        if (cancellation()) return@openQuery null
        certification.acceptFloat(result, cancellation, observer, floatAccept)
    }

    private inline fun <T> openQuery(
        model: LpModel,
        cancellation: ExecutionControl,
        workLimit: Long,
        observer: LpCertificationObserver?,
        crossinline cancelled: () -> T,
        crossinline finish: suspend WorkCursor<T>.(RetainedLpSolver, FloatLpResult?) -> T,
    ): WorkCursor<T> {
        check(!closed && activeSolve == null) { "LP solve session is closed or suspended" }
        require(workLimit >= 0L)
        requireNotNull(model.exactState) { "retained solves require immutable exact authority" }
        return WorkCursor<T>(completed = { activeSolve = null }) {
            cleanupOnFailure(::releaseSolvers) {
                val previous = solver
                val current = prepare(model, cancellation, workLimit) ?: return@WorkCursor cancelled()
                observeQuery(model, workLimit)
                val allowance = if (current === previous) LpFloatAllowance(workLimit, 0) else null
                var stopped = false
                val result = solveFloating(current, observer, allowance) { work ->
                    pauseAt(work)
                    stopped = cancellation()
                    !stopped
                }
                if (stopped) cancelled() else finish(current, result)
            }
        }.also { activeSolve = it }
    }

    private fun observeQuery(model: LpModel, workLimit: Long) {
        val observer = context.onQuery ?: return
        val query = LpQueryObservation(model, workLimit, pricing, componentSplit)
        try {
            observer(query)
        } finally {
            query.release()
        }
    }

    private fun cancelledResult(): CertifiedLpResult {
        releaseSolvers()
        return CertifiedLpResult()
    }

    private fun prepare(model: LpModel, cancellation: ExecutionControl, workLimit: Long): RetainedLpSolver? {
        val state = requireNotNull(model.exactState) { "retained solves require immutable exact authority" }
        if (cancellation()) return null
        val previous = solver
        if (previous?.adopt(state, cancellation) == true) return previous
        solver = null
        previous?.close()
        if (cancellation()) return null
        return newRetainedLpSolver(
            model, cancellation, componentSplit, context.tunedEngineFactory, pricing, workLimit,
            numericalDeductions = context.numericalDeductions,
            feasibilityTolerance = context.feasibilityTolerance,
            tuning = context.tuning,
        )
            .also {
                it.deferUnscaledSourceDiagnostics()
                solver = it
            }
    }

    fun releaseSolvers() {
        val pending = activeSolve
        activeSolve = null
        var failure = runCatching {
            if (pending?.isAdvancing != true) pending?.close()
        }.exceptionOrNull()
        val previous = solver
        solver = null
        val proofs = certification
        certification = LpCertificationSession(context, pricing)
        for (owner in listOfNotNull(previous, proofs)) {
            failure = failure.orFailureOf { owner.close() }
        }
        failure?.let { throw it }
    }

    override fun close() {
        if (closed) return
        closed = true
        releaseSolvers()
    }
}

// Warm hits count only on completion. A paused solve reports the work since its last suspension.
@InternalKlauseApi
suspend inline fun WorkCursor<*>.solveFloating(
    solver: LpSolver,
    observer: LpCertificationObserver?,
    allowance: LpFloatAllowance? = null,
    crossinline cumulative: (Long) -> Long = { it },
    resume: (Long) -> Boolean,
): FloatLpResult? {
    var reported = LpSolveMetrics()
    val component = solver is ComponentLpSolverCapability
    return runFinally({ observer?.observeSolveProgress(solver.lastMetrics - reported, component, true) }) {
        if (solver !is ResumableLpSolver) {
            return if (allowance == null) solver.solve() else (solver as RetainedLpSolver).resolveBounds(allowance)
        }
        solver.openSolve(allowance).use { numerical ->
            var step = numerical.advance(shouldPause = { shouldPause(cumulative(solver.currentWork)) })
            while (step is WorkStep.Paused) {
                val emitted = solver.lastMetrics.copy(warmHits = 0)
                val delta = emitted - reported
                reported = emitted
                observer?.observeSolveProgress(delta, component, false)
                if (!resume(cumulative(solver.currentWork))) return null
                step = numerical.advance(shouldPause = { shouldPause(cumulative(solver.currentWork)) })
            }
            (step as WorkStep.Completed).value
        }
    }
}
