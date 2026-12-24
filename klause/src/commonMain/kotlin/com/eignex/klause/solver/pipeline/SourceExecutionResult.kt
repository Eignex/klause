package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveResult
import com.eignex.klause.solver.execution.SourceExecutionKind
import com.eignex.klause.solver.execution.executionKind
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.stats.PresolveStats
import kotlin.time.Duration

/** Native result of a source operation; adapters retain every producing mechanism's payload. */
sealed class SourceExecutionResult protected constructor(
    /** Original source binding, whose source identity and interpretation remain immutable. */
    val invocation: PreparedSourceInvocation,
    /** Original-unit point acceptance and claim qualification, absent for another source representation. */
    val linearSource: LinearSourceOutcome?,
) : SourceSemanticsOwner {
    protected constructor(invocation: PreparedSourceInvocation) : this(invocation, null)
    override val semantics: EffectiveSourceSemantics = invocation.source.semantics

    /** Source preparation observation, including unchanged and allowance-stopped phases. */
    var preparationStats: PresolveStats? = null
        internal set

    /** Source preparation diagnostics, without a solved witness, bound or terminal. */
    class Prepared internal constructor(
        invocation: PreparedSourceInvocation,
        /** Original model before optional preparation. */
        val originalProblem: Problem,
        /** Prepared model and phase diagnostics. */
        val result: OpenPreparation,
        /** Time spent in the optional preparation phase. */
        val elapsed: Duration,
    ) : SourceExecutionResult(invocation)

    /** Resolved complete-search admission, independent of source witness and terminal qualification. */
    val completeSearchAdmitted: Boolean?
        get() = when (this) {
            is Finite -> result.completeSearchAdmitted
            is Prepared, is Declined, is Refuted -> null
            else -> invocation.admission?.let { admission ->
                ExecutionStrategy.COMPLETE in admission.arms &&
                    invocation.executionKind != SourceExecutionKind.HEURISTIC
            }
        }

    /** Finite preparation, native outcome and scoped engine evidence. */
    class Finite internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: FiniteSolveResult,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Linear search or source-checked heuristic result, including values, limits and rays. */
    class Linear internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: OpenTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Polynomial source satisfaction and native resource telemetry. */
    class Polynomial internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: PolynomialTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Source optimization with algebraic scores and completion attestations. */
    class Quadratic internal constructor(
        invocation: PreparedSourceInvocation,
        /** Result in the quadratic objective surface. */
        val result: QuadraticOptimizationExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Exact function result with its complete native resource observations. */
    class Transcendental internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: TranscendentalTheoryExecution,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Optimization with exact original-function incumbent checks. */
    class TranscendentalOptimization internal constructor(
        invocation: PreparedSourceInvocation,
        /** Optimization verdict and cumulative native work diagnostics. */
        val result: TranscendentalOptimizationExecution,
    ) : SourceExecutionResult(invocation)

    /** Required preparation declined before a native worker could execute. */
    class Declined internal constructor(
        invocation: PreparedSourceInvocation,
        /** Containing interruption or unsupported source preparation. */
        val reason: TerminationReason,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)

    /** Source preparation refutation, without fabricating a producing engine's certificate. */
    class Refuted internal constructor(
        invocation: PreparedSourceInvocation,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource)
}
