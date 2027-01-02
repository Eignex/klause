package com.eignex.klause.propagation

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.PropagationCapability
import com.eignex.klause.projection.CLAUSE_FAST_PATH_TOKEN
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.ProjectionRoleBinding
import com.eignex.klause.projection.ProjectionRoleKey
import com.eignex.klause.projection.ProjectionSlotKey
import com.eignex.klause.projection.ProjectionTable
import com.eignex.klause.projection.UniformFactorFastPath

@InternalKlauseApi
val PropagationProjectionRole = ProjectionRoleKey<PropagationProjection>("propagation")

private val OriginalChecksSlot = ProjectionSlotKey<SelectedProjectionChecks?>("originalChecks")

private val clauseFastPath = UniformFactorFastPath(CLAUSE_FAST_PATH_TOKEN) { it is Clause }

@InternalKlauseApi
fun propagationRoleBinding(
    provider: PropagationProjectionProvider,
): ProjectionRoleBinding<PropagationProjection> {
    val builtIn = provider === BuiltInPropagationProjectionProvider
    return ProjectionRoleBinding(
        key = PropagationProjectionRole,
        provider = provider,
        isBuiltIn = builtIn,
        select = provider::select,
        contributeCapabilities = { descriptor, builder ->
            builder.propagation = descriptor?.capability ?: PropagationCapability.UNSUPPORTED
            builder.propagationCheck = descriptor?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED
            builder.propagationInertReason = descriptor?.inertReason
        },
        uniformFastPath = if (builtIn) clauseFastPath else null,
        support = CpRootBakeSupport,
    )
}

internal val defaultPropagationProviders: FactorProjectionProviders =
    FactorProjectionProviders.Empty.withPropagation(BuiltInPropagationProjectionProvider)

/** Finite-deduction selector registered on these providers, or `null` when absent. */
val FactorProjectionProviders.propagation: PropagationProjectionProvider?
    get() = roleBinding(PropagationProjectionRole)?.provider as? PropagationProjectionProvider

/** Return a copy of these providers with [provider] selecting finite deduction. */
fun FactorProjectionProviders.withPropagation(
    provider: PropagationProjectionProvider,
): FactorProjectionProviders = withRole(propagationRoleBinding(provider))

internal val FactorProjectionProviders.usesBuiltInPropagation: Boolean
    get() = isBuiltIn(PropagationProjectionRole)

@InternalKlauseApi
val PreparedFactorProjections.supportsPropagation: Boolean
    get() = problem.numFactors == 0 || roleTable(PropagationProjectionRole)?.all {
        it != null && it.capability != PropagationCapability.UNSUPPORTED
    } == true

@InternalKlauseApi
val PreparedFactorProjections.nativePropagation: Boolean
    get() = problem.numFactors == 0 || roleTable(PropagationProjectionRole)?.all { it?.builtIn == true } == true

@InternalKlauseApi
val PreparedFactorProjections.allBuiltInClauses: Boolean
    get() = uniformFastPathToken == CLAUSE_FAST_PATH_TOKEN ||
        (nativePropagation && problem.factors.all { it is Clause })

@InternalKlauseApi
val PreparedFactorProjections.originalChecks: SelectedProjectionChecks?
    get() = getOrComputeLocal(OriginalChecksSlot) {
        if (!nativePropagation && problem.factors.indices.any { id ->
                requiresOriginalCheck(id) && problem.factors[id].variables.reals.isEmpty() &&
                    problem.factors[id] !is ObjectiveBoundFactor
            }
        ) SelectedProjectionChecks(this) else null
    }

@InternalKlauseApi
fun PreparedFactorProjections.usesBuiltInPropagation(factorId: Int): Boolean =
    roleDescriptor(PropagationProjectionRole, factorId)?.builtIn == true

internal fun PreparedFactorProjections.requiresOriginalCheck(factorId: Int): Boolean {
    val descriptor = roleDescriptor(PropagationProjectionRole, factorId)
    return descriptor?.builtIn == false && descriptor.assignmentCheck != AssignmentCheckCapability.EXACT
}

@InternalKlauseApi
fun PreparedFactorProjections.hasCompleteFiniteCheck(factorId: Int): Boolean =
    capabilities(factorId).propagationCheck == AssignmentCheckCapability.EXACT ||
        (requiresOriginalCheck(factorId) && problem.factors[factorId].variables.reals.isEmpty() &&
            BuiltInPropagationProjectionProvider.select(problem.factors[factorId])?.assignmentCheck ==
            AssignmentCheckCapability.EXACT)

internal fun PreparedFactorProjections.forOriginalPointCheck(): PreparedFactorProjections? {
    if (supportsPropagation) return this
    val existing = roleTable(PropagationProjectionRole)
    val checks = ProjectionTable.capture(problem.numFactors, existing?.isCompact == true) { index ->
        if (capabilities(index).propagation != PropagationCapability.UNSUPPORTED) {
            existing?.get(index)
        } else {
            val original = BuiltInPropagationProjectionProvider.select(problem.factors[index])
            if (original?.assignmentCheck != AssignmentCheckCapability.EXACT) return null
            original
        }
    }
    return withRoleTable(PropagationProjectionRole, checks)
}

internal fun PreparedFactorProjections.propagator(
    factorId: Int,
    preparation: FactorProjectionPreparation?,
): Propagator = checkNotNull(roleDescriptor(PropagationProjectionRole, factorId)) {
    "unsupported propagation route for factor $factorId"
}.create(problem.factors[factorId], preparation)
