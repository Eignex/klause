package com.eignex.klause.solver

import com.eignex.klause.ir.Factor
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.lp.RelaxationProjection
import com.eignex.klause.propagation.PropagationProjection

/** Deductive participation declared by a selected propagation projection. */
enum class PropagationCapability {
    /** No finite deduction implementation is available. */
    UNSUPPORTED,

    /** Deduction is deliberately absent; another source check must enforce the factor. */
    INERT,

    /** Deductions preserve every source solution. */
    SOUND_FILTERING,

    /** Deductions filter finite interval bounds. */
    BOUNDS_FILTERING,

    /** Deductions can remove interior finite-domain values. */
    DOMAIN_FILTERING,
}

/** Authority of an assignment check supplied by a projection. */
enum class AssignmentCheckCapability {
    /** No assignment check is supplied by this role. */
    UNSUPPORTED,

    /** The role checks the exact source relation at a pinned assignment. */
    EXACT,

    /** A separate exact source completion must certify the assignment. */
    SOURCE_CERTIFICATION,

    /** Other installed source rows enforce this redundant role. */
    REDUNDANT,
}

/** Local-search participation declared by a selected scoring projection. */
enum class ScoringCapability {
    /** No scoring implementation is available. */
    UNSUPPORTED,

    /** This role contributes no score and requires another source check. */
    INERT,

    /** Scores and move deltas agree on discrete violation degree. */
    GRADED,

    /** Scores guide search but require exact source certification. */
    HEURISTIC,
}

/** Linear relaxation authority declared by a selected provider. */
enum class RelaxationCapability {
    /** This role emits no relaxation rows. */
    NONE,

    /** Emitted rows contain every source solution under their stated premises. */
    SOUND,
}

/** Selected factor roles; enforcement still requires the prepared component's complete checks. */
@ConsistentCopyVisibility
data class FactorExecutionCapabilities internal constructor(
    /** Finite deduction participation. */
    val propagation: PropagationCapability,
    /** Authority of the propagation projection's complete-point check. */
    val propagationCheck: AssignmentCheckCapability,
    /** Authority of the scoring projection's complete-point check. */
    val assignmentCheck: AssignmentCheckCapability,
    /** Local-search participation, independent of witness authority. */
    val scoring: ScoringCapability,
    /** Outer linear relaxation participation, never enforcement. */
    val relaxation: RelaxationCapability,
    /** Explanation for a deliberately inert role. */
    val inertReason: String? = null,
)

internal const val CONTINUOUS_ENFORCEMENT =
    "Continuous arithmetic is enforced by exact source certification, outside finite CP."

internal fun describeRoles(
    deduction: PropagationProjection?,
    score: ScoringProjection?,
    rows: RelaxationProjection?,
): FactorExecutionCapabilities = FactorExecutionCapabilities(
    deduction?.capability ?: PropagationCapability.UNSUPPORTED,
    deduction?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED,
    score?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED,
    score?.capability ?: ScoringCapability.UNSUPPORTED,
    rows?.capability ?: RelaxationCapability.NONE,
    deduction?.inertReason ?: score?.inertReason,
)

internal fun Factor.executionCapabilities(
    providers: FactorProjectionProviders = FactorProjectionProviders.Default,
): FactorExecutionCapabilities = providers.capabilities(this)
