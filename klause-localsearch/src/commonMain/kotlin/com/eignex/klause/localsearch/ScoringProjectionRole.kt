package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.factor.bool.Clause
import com.eignex.klause.factor.objective.ObjectiveBoundFactor
import com.eignex.klause.ir.AssignmentCheckCapability
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.IntDomain
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ScoringCapability
import com.eignex.klause.projection.CLAUSE_FAST_PATH_TOKEN
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.projection.ProjectionRoleBinding
import com.eignex.klause.projection.ProjectionRoleKey
import com.eignex.klause.projection.UniformFactorFastPath
import com.eignex.klause.propagation.BakedProblem

@InternalKlauseApi
val ScoringProjectionRole = ProjectionRoleKey<ScoringProjection>("scoring")

private val clauseFastPath = UniformFactorFastPath(CLAUSE_FAST_PATH_TOKEN) { it is Clause }

@InternalKlauseApi
fun scoringRoleBinding(
    provider: ScoringProjectionProvider,
    propagationOnlyFallback: ((Factor) -> Boolean)? = null,
): ProjectionRoleBinding<ScoringProjection> {
    val builtIn = provider === BuiltInScoringProjectionProvider
    val select: (Factor) -> ScoringProjection? = if (builtIn && propagationOnlyFallback != null) {
        { factor ->
            provider.select(factor) ?: if (propagationOnlyFallback(factor)) {
                BuiltInScoringProjectionProvider.propagationOnlyProjection
            } else null
        }
    } else {
        provider::select
    }
    return ProjectionRoleBinding(
        key = ScoringProjectionRole,
        provider = provider,
        isBuiltIn = builtIn,
        select = select,
        contributeCapabilities = { descriptor, builder ->
            builder.scoring = descriptor?.capability ?: ScoringCapability.UNSUPPORTED
            builder.assignmentCheck = descriptor?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED
            builder.scoringInertReason = descriptor?.inertReason
        },
        uniformFastPath = if (builtIn) clauseFastPath else null,
    )
}

/** Local-search scoring selector registered on these providers, or `null` when absent. */
val FactorProjectionProviders.scoring: ScoringProjectionProvider?
    get() = roleBinding(ScoringProjectionRole)?.provider as? ScoringProjectionProvider

/** Return a copy of these providers with [provider] selecting local-search scoring. */
fun FactorProjectionProviders.withScoring(
    provider: ScoringProjectionProvider,
): FactorProjectionProviders = withRole(scoringRoleBinding(provider))

@InternalKlauseApi
val PreparedFactorProjections.builtInScoring: Boolean
    get() = problem.numFactors == 0 || roleTable(ScoringProjectionRole)?.all { it?.builtIn == true } == true

internal val PreparedFactorProjections.uniformExactScoring: Boolean
    get() = problem.numFactors > 0 && builtInScoring &&
        allCapabilities { it.assignmentCheck == AssignmentCheckCapability.EXACT }

@InternalKlauseApi
fun PreparedFactorProjections.usesBuiltInScoring(factorId: Int): Boolean =
    roleDescriptor(ScoringProjectionRole, factorId)?.builtIn == true

internal fun PreparedFactorProjections.requiresOriginalScoringCheck(factorId: Int): Boolean {
    val descriptor = roleDescriptor(ScoringProjectionRole, factorId)
    return descriptor?.builtIn == false &&
        descriptor.assignmentCheck == AssignmentCheckCapability.SOURCE_CERTIFICATION &&
        problem.factors[factorId].variables.reals.isEmpty() &&
        problem.factors[factorId] !is ObjectiveBoundFactor
}

internal fun PreparedFactorProjections.invariant(factorId: Int, domains: Array<IntDomain>?): Invariant =
    checkNotNull(roleDescriptor(ScoringProjectionRole, factorId)) {
        "unsupported local-search route for factor $factorId"
    }.create(problem.factors[factorId], domains)

internal fun Problem.scoringCapability(factor: Factor): ScoringCapability =
    BuiltInScoringProjectionProvider.select(factor)?.capability
        ?: if ((this as? BakedProblem)?.rootBaker?.isPropagationFactor(factor) == true) {
            ScoringCapability.INERT
        } else {
            ScoringCapability.UNSUPPORTED
        }

internal fun Factor.scoringAssignmentCheck(): AssignmentCheckCapability =
    BuiltInScoringProjectionProvider.select(this)?.assignmentCheck ?: AssignmentCheckCapability.UNSUPPORTED
