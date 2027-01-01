package com.eignex.klause.lp

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.RelaxationCapability
import com.eignex.klause.lp.relaxation.LpPreparationCache
import com.eignex.klause.projection.CLAUSE_FAST_PATH_TOKEN
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.ProjectionRoleBinding
import com.eignex.klause.projection.ProjectionRoleKey
import com.eignex.klause.projection.ProjectionSlotKey
import com.eignex.klause.projection.UniformFactorFastPath

@InternalKlauseApi
val RelaxationProjectionRole = ProjectionRoleKey<RelaxationProjection>("relaxation")

private val BuiltInRelaxationSlot = ProjectionSlotKey<Boolean>("builtInRelaxation")
private val RequiresRealSourceCheckSlot = ProjectionSlotKey<Boolean>("requiresRealSourceCheck")

private val clauseFastPath = UniformFactorFastPath(CLAUSE_FAST_PATH_TOKEN) { it is Clause }

@InternalKlauseApi
fun relaxationRoleBinding(
    provider: RelaxationProjectionProvider,
): ProjectionRoleBinding<RelaxationProjection> {
    val builtIn = provider === BuiltInRelaxationProjectionProvider
    return ProjectionRoleBinding(
        key = RelaxationProjectionRole,
        provider = provider,
        isBuiltIn = builtIn,
        select = provider::select,
        contributeCapabilities = { descriptor, builder ->
            builder.relaxation = descriptor?.capability ?: RelaxationCapability.NONE
        },
        uniformFastPath = if (builtIn) clauseFastPath else null,
        createPreparationState = ::LpPreparationCache,
    )
}

/** Linear-relaxation selector registered on these providers, or `null` when absent. */
val FactorProjectionProviders.relaxation: RelaxationProjectionProvider?
    get() = roleBinding(RelaxationProjectionRole)?.provider as? RelaxationProjectionProvider

/** Return a copy of these providers with [provider] selecting model-facing relaxation emission. */
fun FactorProjectionProviders.withRelaxation(
    provider: RelaxationProjectionProvider,
): FactorProjectionProviders = withRole(relaxationRoleBinding(provider))

@InternalKlauseApi
val PreparedFactorProjections.builtInRelaxation: Boolean
    get() = providers.isBuiltIn(RelaxationProjectionRole) || getOrComputeLocal(BuiltInRelaxationSlot) {
        (0 until problem.numFactors).all(::usesBuiltInRelaxation)
    }

@InternalKlauseApi
val PreparedFactorProjections.requiresRealSourceCheck: Boolean
    get() = problem.numRealVars != 0 && getOrComputeLocal(RequiresRealSourceCheckSlot) {
        problem.factors.indices.any { id ->
            problem.factors[id].variables.reals.isNotEmpty() &&
                (capabilities(id).propagationCheck != AssignmentCheckCapability.EXACT || !usesBuiltInRelaxation(id))
        }
    }

@InternalKlauseApi
fun PreparedFactorProjections.usesBuiltInRelaxation(factorId: Int): Boolean {
    val descriptor = roleDescriptor(RelaxationProjectionRole, factorId)
    return descriptor?.builtIn == true ||
        (descriptor == null && BuiltInRelaxationProjectionProvider.select(problem.factors[factorId]) == null)
}

internal fun PreparedFactorProjections.emitRelaxation(
    factorId: Int,
    builder: RelaxationBuilder,
    linear: LinearLpProjection?,
) {
    roleDescriptor(RelaxationProjectionRole, factorId)?.emit(problem.factors[factorId], builder, linear)
}
