package com.eignex.klause.solver.execution

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import kotlin.time.Duration

/** Native result of a source operation; adapters retain every producing mechanism's payload. */
sealed class SourceExecutionResult protected constructor(
    /** Original source binding, whose source identity and interpretation remain immutable. */
    val invocation: PreparedSourceInvocation,
    /** Original-unit point acceptance and claim qualification, absent for another source representation. */
    val linearSource: LinearSourceOutcome?,
    /** What this execution established, in the original source's objective direction and units. */
    val answer: SourceAnswer,
    /** Payload of the engine or preparation that ended the execution, or null when none ran. */
    val evidence: NativeEvidence?,
    /** Native counters of a polynomial or function run, or null when [evidence] holds all there are. */
    val work: RouteWork? = null,
) : SourceSemanticsOwner {
    override val semantics: EffectiveSourceSemantics = invocation.source.semantics

    /** Statistics of the engines that ran, empty when none did. */
    val stats: SolveStats get() = evidence?.stats ?: SolveStats.EMPTY

    /** Recorded cause of an incomplete answer, or null when the producing engine recorded none. */
    open val reason: TerminationReason? get() = evidence?.reason

    // This result as the dispatcher concluded it over its linear source.
    internal abstract fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult

    /** Source preparation observation, including unchanged and allowance-stopped phases. */
    var preparationStats: PresolveStats? = null
        internal set

    /** Resolved complete-search admission, independent of source witness and terminal qualification. */
    val completeSearchAdmitted: Boolean?
        get() = when (evidence) {
            is NativeEvidence.Finite -> evidence.result.completeSearchAdmitted
            is NativeEvidence.Preparation, null -> null
            is NativeEvidence.Open, is NativeEvidence.Quadratic -> invocation.admission?.let { admission ->
                ExecutionStrategy.COMPLETE in admission.arms &&
                    invocation.executionKind != SourceExecutionKind.HEURISTIC
            }
        }

    /** Source preparation diagnostics, without a solved witness, bound or terminal. */
    class Prepared internal constructor(
        invocation: PreparedSourceInvocation,
        originalProblem: Problem,
        result: OpenPreparation,
        elapsed: Duration,
    ) : SourceExecutionResult(
        invocation, null, SourceAnswer.Prepared, NativeEvidence.Preparation(originalProblem, result, elapsed),
    ) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult = this
    }

    /** Finite preparation, native outcome and scoped engine evidence. */
    class Finite internal constructor(
        invocation: PreparedSourceInvocation,
        private val result: FiniteSolveResult,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer, NativeEvidence.Finite(result)) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Finite(invocation, result, answer, linearSource)
    }

    /** Linear search or source-checked heuristic result, including values, limits and rays. */
    class Linear internal constructor(
        invocation: PreparedSourceInvocation,
        private val result: OpenTheoryExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer, NativeEvidence.Open(result)) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Linear(invocation, result, answer, linearSource)
    }

    /** Polynomial source satisfaction and native resource telemetry. */
    class Polynomial internal constructor(
        invocation: PreparedSourceInvocation,
        private val result: PolynomialTheoryExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(
        invocation, linearSource, answer, NativeEvidence.Open(OpenTheoryExecution.Satisfy(result.result)),
        RouteWork.Polynomial(result.stats, result.resource, result.nativeWorkScope, result.nativeResource),
    ) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Polynomial(invocation, result, answer, linearSource)
    }

    /** Source optimization with algebraic scores and completion attestations. */
    class Quadratic internal constructor(
        invocation: PreparedSourceInvocation,
        private val result: QuadraticOptimizationExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer, NativeEvidence.Quadratic(result)) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Quadratic(invocation, result, answer, linearSource)
    }

    /** Exact function result with its complete native resource observations. */
    class Transcendental internal constructor(
        invocation: PreparedSourceInvocation,
        result: TranscendentalTheoryExecution,
        answer: SourceAnswer,
    ) : SourceExecutionResult(
        invocation, null, answer, NativeEvidence.Open(OpenTheoryExecution.Satisfy(result.result)),
        RouteWork.Transcendental(result.workSpent, result.representationDeclined),
    ) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            error("linear source selected function execution")
    }

    /** Optimization with exact original-function incumbent checks. */
    class TranscendentalOptimization internal constructor(
        invocation: PreparedSourceInvocation,
        result: TranscendentalOptimizationExecution,
        answer: SourceAnswer,
    ) : SourceExecutionResult(
        invocation, null, answer, NativeEvidence.Open(result.result),
        RouteWork.Transcendental(result.workSpent, result.representationDeclined),
    ) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            error("linear source selected function execution")
    }

    /** Required preparation declined before a native worker could execute. */
    class Declined internal constructor(
        invocation: PreparedSourceInvocation,
        /** Containing interruption or unsupported source preparation. */
        override val reason: TerminationReason,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, SourceAnswer.Undecided(), null) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Declined(invocation, reason, linearSource)
    }

    /** Source preparation refutation, without fabricating a producing engine's certificate. */
    class Refuted internal constructor(
        invocation: PreparedSourceInvocation,
        answer: SourceAnswer = SourceAnswer.Infeasible,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer, null) {
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Refuted(invocation, answer, linearSource)
    }
}
