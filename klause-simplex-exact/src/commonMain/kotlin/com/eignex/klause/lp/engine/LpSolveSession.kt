package com.eignex.klause.lp.engine

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.orFailureOf
import com.eignex.klause.util.suppressSafely
import com.eignex.klause.util.work.WorkCursor
import com.eignex.klause.util.work.WorkStep

@Suppress("TooGenericExceptionCaught") // Retire every owner while preserving primary and cleanup failures.
@InternalKlauseApi
class LpSolveSession(
    private val context: LpSolveContext = LpSolveContext.Production,
    private val pricing: LpPricingOptions = LpPricingOptions(),
    private val componentSplit: Boolean = true,
) : AutoCloseable {
    private var solver: RetainedLpSolver? = null
    private var certification = LpCertificationSession(context, pricing)
    private var closed = false
    private var activeSolve: WorkCursor<*>? = null

    val lastSolveWork: Long get() = solver?.lastMetrics?.workOps ?: 0L

    @Suppress("LongParameterList")
    fun solve(
        model: LpModel,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workLimit: Long = 0L,
        observer: LpCertificationObserver? = null,
        counterResults: LpCounterResults? = null,
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        floatOffset: Double = 0.0,
        refinementLimits: LpRefinementLimits? = null,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        acceptFloatInfeasibility: Boolean = false,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        citeFloatInfeasibility: Boolean = true,
    ): CertifiedLpResult {
        check(!closed) { "LP solve session is closed" }
        check(activeSolve == null) { "LP solve session is suspended" }
        require(workLimit >= 0L)
        return releasingOnFailure {
            val previous = solver
            val current = prepare(model, cancellation, workLimit)
                ?: return CertifiedLpResult(null, null, null, null, null, false, { null })
            observeQuery(model, workLimit)
            val result = try {
                if (current === previous) current.resolveBounds(LpFloatAllowance(workLimit, 0)) else current.solve()
            } finally {
                observer?.observeSolve(current.lastMetrics, current is ComponentLpSolverCapability)
            }
            certification.certify(model, current, result, cancellation, observer, counterResults,
                refinementLimits, floatAccept, floatOffset, claim, acceptFloatInfeasibility, continuationLimits,
                workLimit = workLimit, citeFloatInfeasibility = citeFloatInfeasibility)
        }
    }

    @Suppress("LongParameterList")
    fun openSolve(
        model: LpModel,
        cancellation: ExecutionControl = ExecutionControl.Never,
        workLimit: Long = 0L,
        observer: LpCertificationObserver? = null,
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        floatOffset: Double = 0.0,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        acceptFloatInfeasibility: Boolean = false,
        counterResults: LpCounterResults? = null,
        refinementLimits: LpRefinementLimits? = null,
        continuationLimits: ExactContinuationLimits = context.continuationLimits,
        citeFloatInfeasibility: Boolean = true,
    ): WorkCursor<CertifiedLpResult> {
        check(!closed && activeSolve == null) { "LP solve session is closed or suspended" }
        require(workLimit >= 0L)
        requireNotNull(model.exactState) { "retained solves require immutable exact authority" }
        return WorkCursor<CertifiedLpResult>(completed = { activeSolve = null }) {
            releasingOnFailure {
                val previous = solver
                val current = prepare(model, cancellation, workLimit)
                    ?: return@WorkCursor cancelledResult()
                observeQuery(model, workLimit)
                val stage = solveFloating(current, current === previous, cancellation, observer, workLimit)
                val result = when (stage) {
                    is FloatingStage.Completed -> stage.result
                    FloatingStage.Cancelled -> return@WorkCursor cancelledResult()
                }
                if (cancellation()) {
                    return@WorkCursor cancelledResult()
                }
                checkpoint(current.lastMetrics.workOps)
                if (cancellation()) return@WorkCursor cancelledResult()
                certification.certify(model, current, result, cancellation, observer, counterResults,
                    floatAccept = floatAccept, floatOffset = floatOffset, claim = claim,
                    acceptFloatInfeasibility = acceptFloatInfeasibility,
                    refinementLimits = refinementLimits, continuationLimits = continuationLimits,
                    workLimit = workLimit, citeFloatInfeasibility = citeFloatInfeasibility)
            }
        }.also { activeSolve = it }
    }

    private inline fun <T> releasingOnFailure(block: () -> T): T = try {
        block()
    } catch (primary: Throwable) {
        try {
            releaseSolvers()
        } catch (cleanup: Throwable) {
            primary.suppressSafely(cleanup)
        }
        throw primary
    }

    // A refused float optimum starts no exact work.
    fun openSolveFloat(
        model: LpModel,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        floatAccept: (FloatLpResult) -> Boolean,
        floatOffset: Double,
    ): WorkCursor<FloatLpResult?> {
        check(!closed && activeSolve == null) { "LP solve session is closed or suspended" }
        requireNotNull(model.exactState) { "retained solves require immutable exact authority" }
        return WorkCursor<FloatLpResult?>(completed = { activeSolve = null }) {
            releasingOnFailure {
                val previous = solver
                val current = prepare(model, cancellation, 0L) ?: return@WorkCursor null
                observeQuery(model, 0L)
                val stage = solveFloating(current, current === previous, cancellation, observer, 0L)
                val result = when (stage) {
                    is FloatingStage.Completed -> stage.result
                    FloatingStage.Cancelled -> return@WorkCursor null
                }
                checkpoint(current.lastMetrics.workOps)
                if (cancellation()) return@WorkCursor null
                certification.acceptFloat(model, result, cancellation, observer, floatAccept, floatOffset)
            }
        }.also { activeSolve = it }
    }

    private suspend fun WorkCursor<*>.solveFloating(
        current: RetainedLpSolver,
        retained: Boolean,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        workLimit: Long,
    ): FloatingStage {
        var reported = LpSolveMetrics()
        fun report(finished: Boolean) {
            val actual = current.lastMetrics
            val emitted = if (finished) actual else actual.copy(warmHits = 0)
            val delta = emitted - reported
            reported = emitted
            observer?.observeSolveProgress(delta, current is ComponentLpSolverCapability, finished)
        }
        var cancelled = false
        val result = try {
            if (current is ResumableLpSolver) {
                current.openSolve(if (retained) LpFloatAllowance(workLimit, 0) else null).use { numerical ->
                    var step = numerical.advance(shouldPause = { shouldPause(current.currentWork) })
                    while (step is WorkStep.Paused) {
                        report(false)
                        pauseAt(current.currentWork)
                        if (cancellation()) {
                            cancelled = true
                            break
                        }
                        step = numerical.advance(shouldPause = { shouldPause(current.currentWork) })
                    }
                    if (cancelled) null else (step as WorkStep.Completed<FloatLpResult?>).value
                }
            } else {
                if (retained) current.resolveBounds(LpFloatAllowance(workLimit, 0)) else current.solve()
            }
        } catch (primary: Throwable) {
            try {
                report(true)
            } catch (cleanup: Throwable) {
                primary.suppressSafely(cleanup)
            }
            throw primary
        }
        report(true)
        return if (cancelled) FloatingStage.Cancelled else FloatingStage.Completed(result)
    }

    private sealed interface FloatingStage {
        class Completed(val result: FloatLpResult?) : FloatingStage
        data object Cancelled : FloatingStage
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
        return CertifiedLpResult(null, null, null, null, null, false, { null })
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
