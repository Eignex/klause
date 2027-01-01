package com.eignex.klause.solver.execution

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SourceSemanticsOwner
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.plan.ExecutionStrategy
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats

/** What a source execution established, with the native payload and counters of the route that ran. */
class SourceExecutionResult internal constructor(
    /** Original source binding, whose source identity and interpretation remain immutable. */
    val invocation: PreparedSourceInvocation,
    /** What this execution established, in the original source's objective direction and units. */
    val answer: SourceAnswer,
    /** Payload of the engine or preparation that ended the execution, or null when none ran. */
    val evidence: NativeEvidence?,
    /** Native counters of a polynomial or function run, or null when [evidence] holds all there are. */
    val work: RouteWork? = null,
    /** Source preparation observation, including unchanged and allowance-stopped phases. */
    val preparationStats: PresolveStats? = null,
    /** Original-unit point acceptance and claim qualification, absent for another source representation. */
    val linearSource: LinearSourceOutcome? = null,
    // Why no engine ran, or null when one did or when preparation disproved the source.
    private val declineReason: TerminationReason? = null,
) : SourceSemanticsOwner {
    override val semantics: EffectiveSourceSemantics get() = invocation.source.semantics

    /** Statistics of the engines that ran, empty when none did. */
    val stats: SolveStats get() = evidence?.stats ?: SolveStats.EMPTY

    /** Recorded cause of an incomplete answer, or null when none is recorded. */
    val reason: TerminationReason? get() = declineReason ?: evidence?.reason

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

    // This result as the dispatcher concluded it over its linear source.
    internal fun concluded(answer: SourceAnswer, linearSource: LinearSourceOutcome): SourceExecutionResult =
        SourceExecutionResult(invocation, answer, evidence, work, preparationStats, linearSource, declineReason)

    internal fun withPreparationStats(stats: PresolveStats): SourceExecutionResult =
        SourceExecutionResult(invocation, answer, evidence, work, stats, linearSource, declineReason)
}

// No engine could run, for example because required preparation is unsupported or was interrupted.
internal fun PreparedSourceInvocation.declined(
    reason: TerminationReason,
    preparationStats: PresolveStats? = null,
): SourceExecutionResult = SourceExecutionResult(
    this, SourceAnswer.Undecided(), null, preparationStats = preparationStats, declineReason = reason,
)

// Preparation disproved the source, without an engine's certificate.
internal fun PreparedSourceInvocation.refuted(preparationStats: PresolveStats? = null): SourceExecutionResult =
    SourceExecutionResult(this, SourceAnswer.Infeasible, null, preparationStats = preparationStats)
