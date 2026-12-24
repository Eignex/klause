package com.eignex.klause.solver.result

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceDerivation
import com.eignex.klause.evidence.SourceEvidenceCheck
import com.eignex.klause.evidence.SourceProofContext
import com.eignex.klause.evidence.SourceResultEvidence
import com.eignex.klause.evidence.SourceScope
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.evidence.QuadraticEngineInvocation
import com.eignex.klause.solver.incumbent.ModelIdentity
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.AlgebraicReal
import com.eignex.klause.util.ExecutionControl

/** A source claim supported by a quadratic optimization attestation. */
enum class QuadraticClaim {
    /** A global objective bound, which need not be attained. */
    Bound,

    /** An attained global optimum. */
    Optimal,

    /** An unattained infimum or supremum, according to the objective sense. */
    UnattainedLimit,

    /** Unlimited objective improvement in the source objective direction. */
    Unbounded,

    /** No source assignment exists under the invocation assumptions. */
    Infeasible,
}

/** A typed optional source derivation package, distinct from the engine's completion label. */
class QuadraticCertificate private constructor(
    internal val model: ModelIdentity,
    /** Mathematical completion reported by the producing engine. */
    val claim: QuadraticClaim,
    /** Original-source evidence when capture was requested. */
    val evidence: SourceResultEvidence?,
    private val attestedScope: SourceScope? = evidence?.scope,
    /** Retained typed engine data; unsupported original bindings withhold independent coverage. */
    val derivation: SourceDerivation? = null,
    internal val invocation: QuadraticEngineInvocation? = null,
) {
    /** Captured original revision, invocation restrictions and objective direction. */
    val scope: SourceScope? get() = attestedScope

    internal fun matchesInvocation(expected: QuadraticEngineInvocation): Boolean = invocation?.matches(expected) == true

    /** Check the actual expected claim against independently supplied original-source semantics. */
    fun verify(
        expected: SourceClaim,
        context: SourceProofContext,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): SourceEvidenceCheck {
        if (attestedScope != null && attestedScope != context.scope) {
            return SourceEvidenceCheck.Rejected("quadratic attestation belongs to a different source invocation")
        }
        val matchingKind = when (claim) {
            QuadraticClaim.Bound -> expected is SourceClaim.Bound
            QuadraticClaim.Optimal -> expected is SourceClaim.Optimal || expected is SourceClaim.Bound
            QuadraticClaim.UnattainedLimit -> expected is SourceClaim.Limit || expected is SourceClaim.Bound
            QuadraticClaim.Unbounded -> expected is SourceClaim.Unbounded || expected is SourceClaim.Ray
            QuadraticClaim.Infeasible -> expected == SourceClaim.Refutation
        }
        if (!matchingKind) {
            return SourceEvidenceCheck.Rejected("quadratic attestation has a different mathematical claim kind")
        }
        return evidence?.verify(expected, context, cancellation)
            ?: SourceEvidenceCheck.Unavailable("quadratic original-source derivation capture unavailable")
    }

    internal companion object {
        fun attested(model: ModelIdentity, scope: SourceScope?, claim: QuadraticClaim): QuadraticCertificate =
            QuadraticCertificate(model, claim, null, scope)

        fun captured(
            original: QuadraticCertificate, claim: QuadraticClaim, evidence: SourceResultEvidence,
        ): QuadraticCertificate = QuadraticCertificate(
            original.model, claim, evidence, derivation = original.derivation, invocation = original.invocation,
        )

        fun engine(
            model: ModelIdentity, invocation: QuadraticEngineInvocation,
            claim: QuadraticClaim, derivation: SourceDerivation,
        ): QuadraticCertificate {
            require(invocation.matchesModel(model)) { "quadratic certificate model differs from its native source" }
            return QuadraticCertificate(model, claim, null, derivation = derivation, invocation = invocation)
        }
    }
}

/** A complete source assignment and its exactly evaluated objective. */
data class QuadraticIncumbent(
    /** Source Boolean, integer and exact real coordinates, including symbolic values. */
    val sample: Sample,
    /** Exact source objective value, without objective-direction conversion. */
    val value: AlgebraicReal,
)

/** A global lower bound for minimization or upper bound for maximization. */
data class QuadraticObjectiveBound(
    /** Exact source objective bound. */
    val value: AlgebraicReal,
    /** True when every feasible objective lies strictly beyond this bound. */
    val strict: Boolean,
    /** Source-scoped bound attestation. */
    val certificate: QuadraticCertificate,
)

/** Exact quadratic optimization results, distinct from finite-objective scores. */
sealed interface QuadraticOptimizationResult {
    /** Original source objective direction. */
    val sense: ObjectiveSense

    /** Finite traversal and heuristic statistics, separate from native arithmetic work. */
    val stats: SolveStats

    /** Optional exact original-source claims, separate from engine completion attestations. */
    val evidence: SourceResultEvidence?

    /** A result retaining a checked source incumbent. */
    sealed interface WithIncumbent : QuadraticOptimizationResult {
        /** Complete checked source assignment and exact objective. */
        val incumbent: QuadraticIncumbent
    }

    /** A checked feasible assignment attaining a proved global bound or satisfying the declared optimality gap. */
    data class Optimal(
        override val incumbent: QuadraticIncumbent,
        /** Matching global bound. */
        val bound: QuadraticObjectiveBound,
        /** Completed source optimum attestation. */
        val certificate: QuadraticCertificate,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
        /** True when [bound] closes the declared gap; [certificate] then certifies that bound, not exact attainment. */
        val gapClosed: Boolean = false,
    ) : WithIncumbent

    /** A proved infimum/supremum that no feasible source assignment attains. */
    data class UnattainedLimit(
        /** Feasible point distinct from the unattained limit. */
        override val incumbent: QuadraticIncumbent,
        /** Strict global bound equal to the unattained limit. */
        val bound: QuadraticObjectiveBound,
        /** Completed source nonattainment attestation. */
        val certificate: QuadraticCertificate,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
    ) : WithIncumbent

    /** A source-valid proof of unlimited improvement, with a checked feasible point. */
    data class Unbounded(
        override val incumbent: QuadraticIncumbent,
        /** Completed source unboundedness attestation. */
        val certificate: QuadraticCertificate,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
    ) : WithIncumbent

    /** A checked incumbent without a completed source optimum proof. */
    data class BestFound(
        override val incumbent: QuadraticIncumbent,
        /** Separately checked global bound, when available. */
        val bound: QuadraticObjectiveBound?,
        /** Cause of incomplete optimization. */
        val reason: TerminationReason,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
    ) : WithIncumbent

    /** A completed refutation covering every source branch. */
    data class Infeasible(
        /** Completed source infeasibility attestation. */
        val certificate: QuadraticCertificate,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
    ) : QuadraticOptimizationResult

    /** No source incumbent or definitive optimization verdict. */
    data class Unknown(
        /** Separately checked global bound, when available. */
        val bound: QuadraticObjectiveBound?,
        /** Cause of incomplete optimization. */
        val reason: TerminationReason,
        override val sense: ObjectiveSense,
        override val stats: SolveStats,
        override val evidence: SourceResultEvidence? = null,
    ) : QuadraticOptimizationResult
}

internal fun QuadraticOptimizationResult.withStats(stats: SolveStats): QuadraticOptimizationResult = when (this) {
    is QuadraticOptimizationResult.Optimal -> copy(stats = stats)
    is QuadraticOptimizationResult.UnattainedLimit -> copy(stats = stats)
    is QuadraticOptimizationResult.Unbounded -> copy(stats = stats)
    is QuadraticOptimizationResult.Infeasible -> copy(stats = stats)
    is QuadraticOptimizationResult.BestFound -> copy(stats = stats)
    is QuadraticOptimizationResult.Unknown -> copy(stats = stats)
}

// A result without an incumbent stays as it is.
internal fun QuadraticOptimizationResult.withIncumbent(point: QuadraticIncumbent): QuadraticOptimizationResult =
    when (this) {
        is QuadraticOptimizationResult.Optimal -> copy(incumbent = point)
        is QuadraticOptimizationResult.UnattainedLimit -> copy(incumbent = point)
        is QuadraticOptimizationResult.Unbounded -> copy(incumbent = point)
        is QuadraticOptimizationResult.BestFound -> copy(incumbent = point)
        is QuadraticOptimizationResult.Infeasible, is QuadraticOptimizationResult.Unknown -> this
    }
