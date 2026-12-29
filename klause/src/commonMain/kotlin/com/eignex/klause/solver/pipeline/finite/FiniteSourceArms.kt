package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.portfolio.PortfolioArmFactory
import com.eignex.klause.presolve.ObjectiveAdjustment
import com.eignex.klause.presolve.retainedCoordinates
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.DerivedSourceArm
import com.eignex.klause.solver.execution.FinitePipelinePreparation
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.forWorker
import com.eignex.klause.solver.execution.placesOf
import com.eignex.klause.solver.execution.restrictedTo
import com.eignex.klause.solver.execution.sourceArmFactories
import com.eignex.klause.solver.execution.sourcePool
import com.eignex.klause.solver.incumbent.EngineInvocation
import com.eignex.klause.solver.incumbent.IncumbentSource
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.independentShare
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.followedBy
import com.eignex.klause.solver.plan.sourceCoordinates
import com.eignex.klause.solver.source.SourcePool
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.solver.source.solveArms
import com.eignex.klause.util.includingStop

// The searches a source brings itself, as arms beside the engines of one finite problem derived from it. A model such a
// search finds counts only once it is completed to a checked sample of that problem.
internal class FiniteSourceArms(
    private val arms: List<SourceSolveArm>,
    private val params: TheoryParams,
    // What the arms minimize, or null when they only satisfy.
    private val cost: FiniteSourceCost? = null,
) {
    // The arms take the ids from [first] on, behind the engines, whose seeds follow their places. An arm whose source
    // states no cost, as that of a block, stays out of a minimization.
    fun factories(
        first: Int,
        binding: EngineInvocation,
        solver: () -> BacktrackSolver,
        toleranceCheck: ((Sample) -> Boolean)?,
    ): List<PortfolioArmFactory> {
        if (binding.linearObjective != null && cost == null) return emptyList()
        return sourceArmFactories(arms, first, binding, { params.forWorker(it) }, cost?.let { it::pool }) { _, limits ->
            finitePointCompletion(solver(), limits.completing(toleranceCheck))
        }
    }

    // The arms of each independent block of that problem.
    fun split(blocks: List<IndependentSourceProjection>): List<FiniteSourceArms> {
        if (blocks.isEmpty()) return emptyList()
        val shared = params.independentShare(blocks.size)
        return arms.restrictedTo(blocks, params.cancellation.includingStop(params.timeout))
            .map { FiniteSourceArms(it, shared) }
    }
}

// The cost of the source in the values of [objective], which presolve may have scaled and moved.
internal class FiniteSourceCost(private val objective: LinearObjective, private val adjustment: ObjectiveAdjustment) {
    fun pool(incumbents: IncumbentSource<Sample, *>): SourcePool =
        sourcePool(incumbents, objective) { adjustment.sourceValue(objective.evaluateExact(it)) }
}

// The arms the source brings to the portfolio of [preparation] when the request asks for one plain solution or the best
// one, or null for none.
internal fun FiniteSolveRequest.sourceArms(
    params: TheoryParams,
    preparation: FinitePipelinePreparation,
): FiniteSourceArms? {
    val invocation = shape.sourceInvocation ?: return null
    val attached = invocation.source
    val brought = invocation.solveArms
    if (brought.isEmpty() || sourceControls != null || engine != FiniteEngine.MIXED) return null
    val cost = when (operation) {
        ExecutionOperation.SATISFY -> if (allSolutions || (solutionCap ?: 1L) > 1L) return null else null
        ExecutionOperation.OPTIMIZE -> sourceCost(preparation) ?: return null
        else -> return null
    }
    val source = attached.factorProblem ?: return null
    val stop = params.cancellation.includingStop(params.timeout)
    val derived = brought.map { arm ->
        DerivedSourceArm(arm, source) {
            preparation.sourceMapping?.retainedCoordinates(stop)?.let { retained ->
                shape.preparedPlan.sourceCoordinates(stop)?.followedBy(retained, stop)?.placesOf(source)
            }
        }
    }
    return FiniteSourceArms(derived, params, cost)
}

// Null when the prepared costs do not give those of the source. A real cost may fall without end, which this lane
// proves by a direction, and a source arm states none.
private fun FiniteSolveRequest.sourceCost(preparation: FinitePipelinePreparation): FiniteSourceCost? {
    val objective = preparation.objective ?: return null
    if (shape.preparedPlan.weightedClauses != null || objective.realCoefficientValues.any { it != 0.0 }) return null
    val mapping = preparation.sourceMapping ?: return FiniteSourceCost(objective, ObjectiveAdjustment())
    if (!mapping.guarantees.objective || !mapping.guarantees.reconstructability) return null
    return FiniteSourceCost(objective, mapping.objectiveAdjustment)
}

private fun TheoryParams.completing(toleranceCheck: ((Sample) -> Boolean)?): BacktrackParams = BacktrackParams(
    maxDecisions = maxDecisions,
    nodeBudget = nodeBudget,
    randomSeed = randomSeed,
    toleranceCheck = toleranceCheck,
    cancellation = cancellation.includingStop(timeout),
)
