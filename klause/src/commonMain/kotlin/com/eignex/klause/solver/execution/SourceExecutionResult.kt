package com.eignex.klause.solver.execution

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryExecution
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalOptimizationExecution
import com.eignex.klause.solver.open.TranscendentalTheoryExecution
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.result.QuadraticOptimizationResult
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
) : SourceSemanticsOwner {
    override val semantics: EffectiveSourceSemantics = invocation.source.semantics

    /** Statistics of the engines that ran, empty when none did. */
    abstract val stats: SolveStats

    /** Recorded cause of an incomplete answer, or null when the producing engine recorded none. */
    abstract val reason: TerminationReason?

    // This result as the dispatcher concluded it over its linear source.
    internal abstract fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult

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
    ) : SourceExecutionResult(invocation, null, SourceAnswer.Prepared) {
        override val stats: SolveStats get() = SolveStats.EMPTY
        override val reason: TerminationReason? get() = null
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult = this
    }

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
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer) {
        private val completed: FiniteSolveOutcome.Completed? get() = result.outcome as? FiniteSolveOutcome.Completed
        override val stats: SolveStats get() = completed?.stats ?: SolveStats.EMPTY
        override val reason: TerminationReason?
            get() = completed?.terminationReason ?: TerminationReason.Timeout.takeIf { stats.run.timedOut }
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Finite(invocation, result, answer, linearSource)
    }

    /** Linear search or source-checked heuristic result, including values, limits and rays. */
    class Linear internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: OpenTheoryExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer) {
        override val stats: SolveStats get() = when (result) {
            is OpenTheoryExecution.Satisfy -> result.result.stats
            is OpenTheoryExecution.Optimize -> result.result.stats
        }
        override val reason: TerminationReason? get() = when (result) {
            is OpenTheoryExecution.Satisfy -> result.result.incompleteReason
            is OpenTheoryExecution.Optimize -> result.result.incompleteReason
        }
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Linear(invocation, result, answer, linearSource)
    }

    /** Polynomial source satisfaction and native resource telemetry. */
    class Polynomial internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: PolynomialTheoryExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer) {
        override val stats: SolveStats get() = result.result.stats
        override val reason: TerminationReason? get() = result.result.incompleteReason
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Polynomial(invocation, result, answer, linearSource)
    }

    /** Source optimization with algebraic scores and completion attestations. */
    class Quadratic internal constructor(
        invocation: PreparedSourceInvocation,
        /** Result in the quadratic objective surface. */
        val result: QuadraticOptimizationExecution,
        answer: SourceAnswer,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer) {
        override val stats: SolveStats get() = result.result.stats
        override val reason: TerminationReason? get() = when (val optimum = result.result) {
            is QuadraticOptimizationResult.BestFound -> optimum.reason
            is QuadraticOptimizationResult.Unknown -> optimum.reason
            else -> null
        }
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Quadratic(invocation, result, answer, linearSource)
    }

    /** Exact function result with its complete native resource observations. */
    class Transcendental internal constructor(
        invocation: PreparedSourceInvocation,
        /** Unmodified native result. */
        val result: TranscendentalTheoryExecution,
        answer: SourceAnswer,
    ) : SourceExecutionResult(invocation, null, answer) {
        override val stats: SolveStats get() = result.result.stats
        override val reason: TerminationReason? get() = result.result.incompleteReason
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            error("linear source selected function execution")
    }

    /** Optimization with exact original-function incumbent checks. */
    class TranscendentalOptimization internal constructor(
        invocation: PreparedSourceInvocation,
        /** Optimization verdict and cumulative native work diagnostics. */
        val result: TranscendentalOptimizationExecution,
        answer: SourceAnswer,
    ) : SourceExecutionResult(invocation, null, answer) {
        override val stats: SolveStats get() = result.result.result.stats
        override val reason: TerminationReason? get() = result.result.result.incompleteReason
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            error("linear source selected function execution")
    }

    /** Required preparation declined before a native worker could execute. */
    class Declined internal constructor(
        invocation: PreparedSourceInvocation,
        /** Containing interruption or unsupported source preparation. */
        override val reason: TerminationReason,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, SourceAnswer.Undecided()) {
        override val stats: SolveStats get() = SolveStats.EMPTY
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Declined(invocation, reason, linearSource)
    }

    /** Source preparation refutation, without fabricating a producing engine's certificate. */
    class Refuted internal constructor(
        invocation: PreparedSourceInvocation,
        answer: SourceAnswer = SourceAnswer.Infeasible,
        linearSource: LinearSourceOutcome? = null,
    ) : SourceExecutionResult(invocation, linearSource, answer) {
        override val stats: SolveStats get() = SolveStats.EMPTY
        override val reason: TerminationReason? get() = null
        override fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
            Refuted(invocation, answer, linearSource)
    }
}

private val OpenTheoryResult.incompleteReason: TerminationReason? get() = (this as? OpenTheoryResult.Unknown)?.reason

private val OpenTheoryOptimum.incompleteReason: TerminationReason? get() = (this as? OpenTheoryOptimum.Bounded)?.reason
