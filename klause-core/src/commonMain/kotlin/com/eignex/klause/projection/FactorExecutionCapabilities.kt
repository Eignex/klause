package com.eignex.klause.projection

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.ir.ScoringCapability

/** Selected factor roles; enforcement still requires the prepared component's complete checks. */
@ConsistentCopyVisibility
data class FactorExecutionCapabilities @InternalKlauseApi constructor(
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

@InternalKlauseApi
fun Factor.executionCapabilities(providers: FactorProjectionProviders): FactorExecutionCapabilities =
    providers.capabilities(this)
