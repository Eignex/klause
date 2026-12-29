package com.eignex.klause.solver.source

import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.Factor
import com.eignex.klause.ir.Lit
import com.eignex.klause.ir.NumberedBooleanProblem
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.WeightedClauseSource
import com.eignex.klause.lowering.WeightedUnitCosts
import com.eignex.klause.lowering.appendClauseViolationDefinition
import com.eignex.klause.presolve.SourceMapping
import com.eignex.klause.presolve.SourceRebuilds
import com.eignex.klause.presolve.TransformationGuarantees
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.SourceDefinitionReferences
import com.eignex.klause.solver.plan.prepareExecutionPlan
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.MAX_EXACT_INTEGER
import com.eignex.klause.util.stoppedAfter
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
    var exactHeadroom = MAX_EXACT_INTEGER - fixedCost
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
        if (cancellation.stoppedAfter() || !costs.fold(softLiterals[index][0], softWeights[index])) return null
    }
    val layout = (problem as? NumberedBooleanProblem)?.layout
    return PreparedWeightedUnitSource(problem, costs.objective().toLinearObjective().inBooleanLayout(layout))
}

private fun WeightedClauseSource.encodePricedUnits(cancellation: ExecutionControl): PreparedWeightedUnitSource? {
    val width = problem.numBoolVars.toLong() + numSoftClauses
    val size = problem.numFactors + 2L * numSoftClauses
    if (width > Lit.MAX_BOOL_VARS || size > Int.MAX_VALUE || cancellation()) return null
    val guardCosts = WeightedUnitCosts(width.toInt(), fixedCost)
    val sourceCosts = WeightedUnitCosts(problem.numBoolVars, fixedCost)
    val factors = arrayOfNulls<Factor>(size.toInt())
    for (index in problem.factors.indices) {
        if (cancellation.stoppedAfter()) return null
        factors[index] = problem.factors[index]
    }
    val folds = ArrayList<BoolFoldDefinition>(numSoftClauses)
    var nextFactor = problem.numFactors
    for (index in softWeights.indices) {
        if (cancellation.stoppedAfter(3)) return null
        val guard = problem.numBoolVars + index
        guardCosts.priceGuard(guard, softWeights[index])
        check(sourceCosts.fold(softLiterals[index][0], softWeights[index]))
        folds.add(appendClauseViolationDefinition(softLiterals[index], guard) { factors[nextFactor++] = it })
    }
    if (cancellation()) return null
    @Suppress("UNCHECKED_CAST")
    val encoded = Problem(
        width.toInt(), 0, emptyArray(), factors as Array<Factor>,
        settings = problem.settings, semantics = problem.semantics, skipFactorValidation = true,
    )
    val layout = (problem as? NumberedBooleanProblem)?.layout
    return PreparedWeightedUnitSource(
        if (layout == null) encoded else NumberedBooleanProblem(encoded, layout),
        guardCosts.objective().toLinearObjective().inBooleanLayout(layout),
        sourceCosts.objective().toLinearObjective().inBooleanLayout(layout),
        SourceDefinitionReferences(emptyIntArray(), folds),
    )
}
