package com.eignex.klause.solver.pipeline

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.LinearObjectiveSpec
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lowering.appendClauseViolationDefinition
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.WeightedUnitCosts
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.arrays.emptyIntArray

internal class PreparedWeightedUnitSource(
    val problem: Problem,
    val objective: LinearObjective,
    val sourceObjective: LinearObjective = objective,
    val definitions: SourceDefinitionReferences? = null,
) {
    fun selectGuardedRoute(
        request: SourceSetupRequest,
        source: WeightedClauseSource,
        projections: PreparedFactorProjections,
        cancellation: ExecutionControl,
    ): SourceRouteSelection? {
        val plan = problem.prepareExecutionPlan(
            original = source.problem,
            objective = null,
            maximize = false,
            preferFinite = true,
            providers = request.providers,
            projections = projections.withAppendedFactors(problem),
            cancellation = cancellation,
        )
        val ownership = plan.componentPlan?.takeIf { it.theoryPipeline == ProblemPipeline.FINITE_CP } ?: return null
        val mapping = SourceMapping(
            source.problem, problem, TransformationGuarantees.IDENTITY,
            SourceRebuilds(emptyList(), sourceBoolVars = source.problem.numBoolVars),
        )
        val guarded = plan.withWeightedClauses(source, objective, sourceObjective).withFiniteSourceMapping(mapping)
        return SourceRouteSelection(
            request, SourceProblemRoute.Finite(problem, ownership, guarded), cancellation,
            workingDefinitionReferences = checkNotNull(definitions),
        )
    }
}

internal fun WeightedClauseSource.prepareUnitCosts(cancellation: ExecutionControl): PreparedWeightedUnitSource? {
    // The local-search linear path compares incumbent values as doubles.
    var exactHeadroom = (1L shl 53) - fixedCost
    val first = softWeights.firstOrNull()
    var uniform = true
    for (index in softWeights.indices) {
        cancellation.charge(1)
        val weight = softWeights[index]
        if (cancellation() || softLiterals[index].size != 1 || weight > exactHeadroom) return null
        exactHeadroom -= weight
        if (weight != first) uniform = false
    }
    if (cancellation()) return null
    if (!uniform) return encodePricedUnits(cancellation)
    val costs = WeightedUnitCosts(problem.numBoolVars, fixedCost)
    for (index in softWeights.indices) {
        cancellation.charge(1)
        if (cancellation() || !costs.fold(softLiterals[index][0], softWeights[index])) return null
    }
    return PreparedWeightedUnitSource(problem, costs.objective())
}

private fun WeightedClauseSource.encodePricedUnits(cancellation: ExecutionControl): PreparedWeightedUnitSource? {
    val width = problem.numBoolVars.toLong() + numSoftClauses
    val size = problem.numFactors + 2L * numSoftClauses
    if (width > Int.MAX_VALUE || size > Int.MAX_VALUE || cancellation()) return null
    val weights = LongArray(width.toInt())
    val sourceCosts = WeightedUnitCosts(problem.numBoolVars, fixedCost)
    val factors = arrayOfNulls<Factor>(size.toInt())
    for (index in problem.factors.indices) {
        cancellation.charge(1)
        if (cancellation()) return null
        factors[index] = problem.factors[index]
    }
    val folds = ArrayList<BoolFoldDefinition>(numSoftClauses)
    var nextFactor = problem.numFactors
    for (index in softWeights.indices) {
        cancellation.charge(3)
        if (cancellation()) return null
        val guard = problem.numBoolVars + index
        weights[guard] = softWeights[index]
        check(sourceCosts.fold(softLiterals[index][0], softWeights[index]))
        folds.add(appendClauseViolationDefinition(softLiterals[index], guard) { factors[nextFactor++] = it })
    }
    if (cancellation()) return null
    @Suppress("UNCHECKED_CAST")
    val encoded = Problem(width.toInt(), 0, emptyArray(), factors as Array<Factor>,
        settings = problem.settings, semantics = problem.semantics)
    val objective = LinearObjectiveSpec.takeBoolWeights(weights, fixedCost).toLinearObjective()
    return PreparedWeightedUnitSource(
        encoded, objective, sourceCosts.objective(), SourceDefinitionReferences(emptyIntArray(), folds),
    )
}
