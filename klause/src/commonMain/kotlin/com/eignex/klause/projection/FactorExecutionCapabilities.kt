package com.eignex.klause.projection

import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.localsearch.ScoringProjection
import com.eignex.klause.lp.RelaxationProjection
import com.eignex.klause.propagation.PropagationProjection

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
