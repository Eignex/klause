package com.eignex.klause.solver.execution

import com.eignex.klause.ir.Problem
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.OpenPreparation
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.stats.SolveStats
import kotlin.time.Duration

/**
 * Payload of the engine or preparation that ended a source execution, in the producer's own terms.
 *
 * [SourceExecutionResult.answer] states the outcome in source direction and units. The payload keeps what the answer
 * leaves out, such as certificates, publications and preparation.
 */
sealed class NativeEvidence {
    internal abstract val stats: SolveStats

    // Recorded cause of an incomplete payload, or null when its producer recorded none.
    internal abstract val reason: TerminationReason?

    /** Source preparation diagnostics, without a solved witness, bound or terminal. */
    class Preparation internal constructor(
        /** Original model before optional preparation. */
        val originalProblem: Problem,
        /** Prepared model and phase diagnostics. */
        val result: OpenPreparation,
        /** Time spent in the optional preparation phase. */
        val elapsed: Duration,
    ) : NativeEvidence() {
        override val stats: SolveStats get() = SolveStats.EMPTY
        override val reason: TerminationReason? get() = null
    }

    /** Finite preparation, native outcome and scoped engine evidence. */
    class Finite internal constructor(
        /** Unmodified native result. */
        val result: FiniteSolveResult,
    ) : NativeEvidence() {
        private val completed: FiniteSolveOutcome.Completed? get() = result.outcome as? FiniteSolveOutcome.Completed
        override val stats: SolveStats get() = completed?.stats ?: SolveStats.EMPTY
        override val reason: TerminationReason?
            get() = completed?.terminationReason ?: TerminationReason.Timeout.takeIf { stats.run.timedOut }
    }

    /** Verdict or optimum of an open theory over linear, polynomial or function constraints. */
    class Open internal constructor(
        /** Unmodified native result, including values, limits and rays. */
        val execution: OpenTheoryExecution,
    ) : NativeEvidence() {
        override val stats: SolveStats get() = when (execution) {
            is OpenTheoryExecution.Satisfy -> execution.result.stats
            is OpenTheoryExecution.Optimize -> execution.result.stats
        }
        override val reason: TerminationReason? get() = when (execution) {
            is OpenTheoryExecution.Satisfy -> (execution.result as? OpenTheoryResult.Unknown)?.reason
            is OpenTheoryExecution.Optimize -> (execution.result as? OpenTheoryOptimum.Bounded)?.reason
        }
    }

    /** Optimum over algebraic scores, with completion attestations and the counters of its run. */
    class Quadratic internal constructor(
        /** Result in the quadratic objective surface. */
        val execution: QuadraticOptimizationExecution,
    ) : NativeEvidence() {
        override val stats: SolveStats get() = execution.result.stats
        override val reason: TerminationReason? get() = when (val optimum = execution.result) {
            is QuadraticOptimizationResult.BestFound -> optimum.reason
            is QuadraticOptimizationResult.Unknown -> optimum.reason
            else -> null
        }
    }
}
