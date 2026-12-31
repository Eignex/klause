package com.eignex.klause.solver.plan

import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.BuiltInScoringProjectionProvider
import com.eignex.klause.localsearch.ScoringProjectionProvider
import com.eignex.klause.localsearch.ScoringProjectionRole
import com.eignex.klause.localsearch.scoringRoleBinding
import com.eignex.klause.lp.BuiltInRelaxationProjectionProvider
import com.eignex.klause.lp.RelaxationProjectionProvider
import com.eignex.klause.lp.RelaxationProjectionRole
import com.eignex.klause.lp.relaxationRoleBinding
import com.eignex.klause.projection.FactorExecutionCapabilities
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.executionCapabilities
import com.eignex.klause.propagation.BuiltInPropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjectionProvider
import com.eignex.klause.propagation.PropagationProjectionRole
import com.eignex.klause.propagation.Propagator
import com.eignex.klause.propagation.attachedFactorProjections
import com.eignex.klause.propagation.propagationRoleBinding
import com.eignex.klause.theory.BuiltInEncoderProvider
import com.eignex.klause.theory.EncoderProjectionRole
import com.eignex.klause.theory.EncoderProvider
import com.eignex.klause.theory.EncodingTarget
import com.eignex.klause.theory.encoderRoleBinding

private val DEFAULT_PROJECTION_PROVIDERS: FactorProjectionProviders = FactorProjectionProviders.builtInDefault(
    roles = mapOf(
        PropagationProjectionRole to propagationRoleBinding(BuiltInPropagationProjectionProvider),
        ScoringProjectionRole to scoringRoleBinding(BuiltInScoringProjectionProvider) { it is Propagator },
        RelaxationProjectionRole to relaxationRoleBinding(BuiltInRelaxationProjectionProvider),
    ),
    keyedRoles = mapOf(
        EncoderProjectionRole to encoderRoleBinding(BuiltInEncoderProvider),
    ),
)

/** Built-in provider selection wiring propagation, scoring, relaxation, and theory encoders. */
fun FactorProjectionProviders.Companion.default(): FactorProjectionProviders = DEFAULT_PROJECTION_PROVIDERS

/** Construct a [FactorProjectionProviders] binding built-in defaults for any omitted role. */
@Suppress("FunctionNaming")
fun FactorProjectionProviders(
    propagation: PropagationProjectionProvider = BuiltInPropagationProjectionProvider,
    scoring: ScoringProjectionProvider = BuiltInScoringProjectionProvider,
    relaxation: RelaxationProjectionProvider = BuiltInRelaxationProjectionProvider,
    encoder: EncoderProvider = BuiltInEncoderProvider,
    encodingTargets: Set<EncodingTarget> = emptySet(),
): FactorProjectionProviders = FactorProjectionProviders.Empty
    .withRole(propagationRoleBinding(propagation))
    .withRole(scoringRoleBinding(scoring) { it is Propagator })
    .withRole(relaxationRoleBinding(relaxation))
    .withKeyedRole(encoderRoleBinding(encoder, encodingTargets))

internal fun Problem.selectedFactorProjections(): PreparedFactorProjections =
    attachedFactorProjections() ?: DEFAULT_PROJECTION_PROVIDERS.prepare(this)

internal fun Factor.executionCapabilities(): FactorExecutionCapabilities =
    executionCapabilities(DEFAULT_PROJECTION_PROVIDERS)
