package com.eignex.klause.lp.engine

import com.eignex.klause.simplex.exact.ExactContinuationLimits
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCursor
import com.eignex.klause.util.WorkStep
import com.eignex.klause.util.orFailureOf

@Suppress("TooGenericExceptionCaught") // Retire every owner while preserving primary and cleanup failures.
internal class LpSolveSession(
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
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        floatOffset: Double = 0.0,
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
            certification.certify(model, current, result, cancellation, observer, counterResults = null,
                floatAccept = floatAccept, floatOffset = floatOffset, claim = claim,
                acceptFloatInfeasibility = acceptFloatInfeasibility, continuationLimits = continuationLimits,
                workLimit = workLimit, citeFloatInfeasibility = citeFloatInfeasibility)
        }
    }

    fun openSolve(
        model: LpModel,
        cancellation: ExecutionControl = ExecutionControl.Never,
        observer: LpCertificationObserver? = null,
        floatAccept: ((FloatLpResult) -> Boolean)? = null,
        floatOffset: Double = 0.0,
        claim: LpClaim = LpClaim.ATTAINED_OPTIMUM,
        acceptFloatInfeasibility: Boolean = false,
        counterResults: LpCounterResults? = null,
        citeFloatInfeasibility: Boolean = true,
    ): WorkCursor<CertifiedLpResult> = openQuery(model, cancellation, observer, ::cancelledResult) { current, result ->
        if (cancellation()) return@openQuery cancelledResult()
        checkpoint(current.lastMetrics.workOps)
        if (cancellation()) return@openQuery cancelledResult()
        certification.certify(
            model, current, result, cancellation, observer, counterResults,
            floatAccept = floatAccept, floatOffset = floatOffset, claim = claim,
            acceptFloatInfeasibility = acceptFloatInfeasibility, citeFloatInfeasibility = citeFloatInfeasibility,
        )
    }

    private inline fun <T> releasingOnFailure(block: () -> T): T = try {
        block()
    } catch (primary: Throwable) {
        primary.orFailureOf { releaseSolvers() }
        throw primary
    }

    // A refused float optimum starts no exact work.
    fun openSolveFloat(
        model: LpModel,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        floatAccept: (FloatLpResult) -> Boolean,
        floatOffset: Double,
    ): WorkCursor<FloatLpResult?> = openQuery(model, cancellation, observer, { null }) { current, result ->
        checkpoint(current.lastMetrics.workOps)
        if (cancellation()) return@openQuery null
        certification.acceptFloat(model, result, cancellation, observer, floatAccept, floatOffset)
    }

    private inline fun <T> openQuery(
        model: LpModel,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        crossinline cancelled: () -> T,
        crossinline finish: suspend WorkCursor<T>.(RetainedLpSolver, FloatLpResult?) -> T,
    ): WorkCursor<T> {
        check(!closed && activeSolve == null) { "LP solve session is closed or suspended" }
        requireNotNull(model.exactState) { "retained solves require immutable exact authority" }
        return WorkCursor<T>(completed = { activeSolve = null }) {
            releasingOnFailure {
                val previous = solver
                val current = prepare(model, cancellation, 0L) ?: return@WorkCursor cancelled()
                observeQuery(model, 0L)
                val result = solveFloating(current, current === previous, cancellation, observer) {
                    return@WorkCursor cancelled()
                }
                finish(current, result)
            }
        }.also { activeSolve = it }
    }

    private suspend inline fun WorkCursor<*>.solveFloating(
        current: RetainedLpSolver,
        retained: Boolean,
        cancellation: ExecutionControl,
        observer: LpCertificationObserver?,
        onCancelled: () -> Nothing,
    ): FloatLpResult? {
        val progress = LpSolveProgress(current, observer)
        val allowance = if (retained) LpFloatAllowance(0L, 0) else null
        var cancelled = false
        val result = try {
            if (current is ResumableLpSolver) {
                current.openSolve(allowance).use { numerical ->
                    var step = numerical.advance(shouldPause = { shouldPause(current.currentWork) })
                    while (step is WorkStep.Paused) {
                        progress.report(false)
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
                if (retained) current.resolveBounds(allowance) else current.solve()
            }
        } catch (primary: Throwable) {
            primary.orFailureOf { progress.report(true) }
            throw primary
        }
        progress.report(true)
        if (cancelled) onCancelled()
        return result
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

internal class LpSolveProgress(private val solver: LpSolver, private val observer: LpSolveObserver?) {
    private var reported = LpSolveMetrics()

    fun report(finished: Boolean) {
        val actual = solver.lastMetrics
        val emitted = if (finished) actual else actual.copy(warmHits = 0)
        val delta = emitted - reported
        reported = emitted
        observer?.observeSolveProgress(delta, solver is ComponentLpSolverCapability, finished)
    }
}
