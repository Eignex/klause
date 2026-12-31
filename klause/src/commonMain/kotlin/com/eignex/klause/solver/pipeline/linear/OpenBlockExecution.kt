package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceClaim
import com.eignex.klause.evidence.SourceCondition
import com.eignex.klause.evidence.SourceCoordinate
import com.eignex.klause.evidence.rationalBound
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.OptimalityTolerance
import com.eignex.klause.ir.Problem
import com.eignex.klause.presolve.ObjectiveAdjustment
import com.eignex.klause.presolve.composeBlockModelSignatures
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.BlockComposer
import com.eignex.klause.solver.execution.BlockTurn
import com.eignex.klause.solver.execution.blockTurn
import com.eignex.klause.solver.execution.joinIndependentWitnesses
import com.eignex.klause.solver.execution.restrictedTo
import com.eignex.klause.solver.execution.smallestFirst
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SharedTheoryBudget
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.refutedOpenExecution
import com.eignex.klause.solver.open.shortenDeadline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.compactGroups
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.solver.plan.weighs
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.SourceSolveArm
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.theory.EncoderDecline
import com.eignex.util.numbers.BigFraction
import kotlin.time.Duration

private sealed interface OpenBlockTarget {
    class Open(val request: OpenTheoryRequest) : OpenBlockTarget
    class Finite(val selection: PreparedFactorProjections) : OpenBlockTarget
}

internal fun solveOpenBlocks(
    request: OpenTheoryRequest,
    layout: IndependentLayout,
    params: TheoryParams,
    engine: FiniteEngine,
    cores: Int,
    values: OpenSourceObjective?,
    publication: SourcePublicationObserver,
    tuning: EngineTuning = EngineTuning.DEFAULT,
    sourceArms: List<SourceSolveArm> = emptyList(),
): OpenTheoryExecution? {
    val stop = params.cancellation.includingStop(params.timeout)
    // An unattained infimum needs a checked approach in the original source scope.
    if (values?.context?.allPremises { _, premise -> !premise.inequality.strict && !stop() } == false) return null
    val objective = request.minimizedObjective
    val groups = compactGroups(layout.groups, OPEN_BLOCK_COMPACTION_MIN_GROUPS,
        hasObjective = objective?.let { cost ->
            { group: IntArray ->
                group.any { id ->
                    val factor = request.model.factors[id]
                    cost.weighs(factor.boolVars, factor.intVars, factor.variables.reals)
                }
            }
        },
        isTiny = { it.size <= OPEN_BLOCK_TINY_MAX_FACTORS }, merge = ::mergeOpenFactorGroups)
    if (groups.size < 2) return null
    val projected = layout.selection.projectBlocks(groups, stop) ?: return null
    fun hasObjective(block: IndependentSourceProjection): Boolean =
        objective?.weighs(block.bools, block.ints, block.reals) == true
    val blocks = projected.smallestFirst(::hasObjective)
    val targets = blocks.map { block ->
        val model = block.selection.problem
        val selected = model.componentPlan(block.selection, cancellation = stop)
        if (stop() || selected.encodingDecline == EncoderDecline.RESOURCE) return null
        val blockObjective = if (hasObjective(block)) objective?.let(block::objective) else null
        if (selected.theoryPipeline == ProblemPipeline.FINITE_CP && blockObjective == null &&
            !engine.isWitnessOnly
        ) {
            val prepared = model.preparedWithComponents(selected)
            if (prepared.capabilities.admission(FiniteEngine.BACKTRACK, ExecutionOperation.SATISFY).runnable) {
                return@map OpenBlockTarget.Finite(block.selection)
            }
        }
        val plan = if (selected.theoryPipeline == ProblemPipeline.FINITE_CP) {
            selected.forLinearConditions(model, retainEmptyTheory = true, cancellation = stop) ?: return null
        } else selected
        if (stop() || plan.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN) return null
        OpenBlockTarget.Open(
            OpenTheoryRequest(model, blockObjective, componentPlan = plan,
                presolveConfig = request.presolveConfig, presolveCancellation = request.presolveCancellation,
                presolveBudget = request.presolveBudget, solutionSetSensitive = request.solutionSetSensitive),
        )
    }
    val blockArms = sourceArms.restrictedTo(blocks, stop)
    return composeOpenBlocks(request, layout, params, blocks, values, publication) { index, controls ->
        when (val target = targets[index]) {
            is OpenBlockTarget.Finite -> solveIndependentFinite(
                target.selection, controls, tuning,
            )
            is OpenBlockTarget.Open -> OpenTheoryPipeline.execute(
                target.request, controls, engine, cores, null, tuning,
                // A block script leaves the objective of its source out.
                if (target.request.objective == null) blockArms[index] else emptyList(),
            )
        }
    }
}

internal fun composeOpenBlocks(
    request: OpenTheoryRequest,
    layout: IndependentLayout,
    params: TheoryParams,
    blocks: List<IndependentSourceProjection>,
    values: OpenSourceObjective?,
    publication: SourcePublicationObserver,
    solve: (Int, TheoryParams) -> OpenTheoryExecution,
): OpenTheoryExecution = composeOpenBlocks(
    request = request,
    layout = layout,
    params = params,
    blocks = blocks,
    values = values,
    publication = publication,
    workingModel = request.model,
    workingObjective = request.minimizedObjective,
    gapTolerance = request.gapTolerance,
    objectiveAdjustment = ObjectiveAdjustment(),
    solve = solve,
)

@Suppress("LongParameterList")
internal fun composeOpenBlocks(
    request: OpenTheoryRequest,
    layout: IndependentLayout,
    params: TheoryParams,
    blocks: List<IndependentSourceProjection>,
    values: OpenSourceObjective?,
    publication: SourcePublicationObserver,
    workingModel: Problem,
    workingObjective: LinearObjective?,
    gapTolerance: OptimalityTolerance?,
    objectiveAdjustment: ObjectiveAdjustment = ObjectiveAdjustment(),
    solve: (Int, TheoryParams) -> OpenTheoryExecution,
): OpenTheoryExecution {
    val composer = BlockComposer(blocks)
    val stop = params.cancellation.includingStop(params.timeout)
    val budget = SharedTheoryBudget(params)
    val ceiling = request.presolveCancellation.phaseCeiling
    val blockSignatures = arrayOfNulls<String>(blocks.size)
    var presolve: PresolveStats? = null
    var ray = false
    var direction: List<BigFraction>? = null
    fun report() = composer.stats().copy(
        presolve = (presolve ?: PresolveStats()).copy(
            modelSignature = composeBlockModelSignatures(blockSignatures.asList()),
            components = layout.stats.copy(outcomes = composer.outcomes),
        ),
    )
    val refuted = composer.passes(halted = { stop() }) { index, remaining ->
        val controls = budget.nextShare(remaining)
            .shortenDeadline(1.0 / remaining, OPEN_BLOCK_MIN_DEADLINE)
            .copy(nodeBudget = params.nodeBudget?.trackedChild())
        val ceilingLeft = ceiling?.left
        val turn = when (val solved = solve(index, controls)) {
            is OpenTheoryExecution.Satisfy ->
                solved.result.blockTurn(if (workingObjective == null) "SAT" else "OPTIMAL")
            is OpenTheoryExecution.Optimize -> {
                if (solved.result is OpenTheoryOptimum.Unbounded) {
                    ray = true
                    blocks[index].extractLocalDirection(solved)?.let { direction = blocks[index].liftDirection(it) }
                }
                solved.result.optimumTurn()
            }
        }
        budget.debit(controls, turn.stats)
        // Presolve pays for its own time in a block, not for the search behind it.
        if (ceiling != null && ceilingLeft != null) {
            ceiling.exclude(ceilingLeft - ceiling.left - (turn.stats.presolve?.effort?.elapsed ?: Duration.ZERO))
        }
        presolve = mergeBlockPresolve(presolve, turn.stats.presolve)
        blockSignatures[index] = turn.stats.presolve?.modelSignature
        turn
    }
    if (refuted) return refutedOpenExecution(workingObjective, report())
    val joined = if (composer.undecided.isEmpty() && !params.cancellation()) {
        joinIndependentWitnesses(workingModel, composer.points, params.cancellation)
    } else null
    val incomplete = if (stop()) params.preparationStopReason(stop)
    else composer.reason ?: TerminationReason.BudgetExhausted
    if (workingObjective == null) {
        return OpenTheoryExecution.Satisfy(if (joined == null) OpenTheoryResult.Unknown(incomplete, report())
        else OpenTheoryResult.Sat(joined, report()))
    }
    val sample = joined?.toSample(workingModel)
    val value = sample?.let { objectiveAdjustment.sourceValue(workingObjective.evaluateExact(it)) }
    if (sample != null) values?.publish(sample, publication)
    val lower = composer.bound(BigFraction.ofLong(workingObjective.constant))
        ?.let(objectiveAdjustment::sourceValue)
    val result = when {
        joined == null || value == null -> OpenTheoryOptimum.Bounded(null, null, incomplete, report())
        ray -> OpenTheoryOptimum.Unbounded(joined, value, report())
        lower != null && gapTolerance.closesGap(value, lower) ->
            OpenTheoryOptimum.Optimal(joined, value, report(), gapBound = lower.takeIf { it < value })
        else -> OpenTheoryOptimum.Bounded(joined, value, incomplete, report())
    }
    return OpenTheoryExecution.Optimize(result, OpenEvidence(
        publication = publication.latest,
        componentBound = lower,
        recessionDirection = direction,
    ))
}

private fun IndependentSourceProjection.extractLocalDirection(
    solved: OpenTheoryExecution.Optimize,
): List<BigFraction>? {
    solved.evidence.recessionDirection?.let { return it }
    val claim = solved.result.linearResult?.terminal?.claim as? SourceClaim.Ray ?: return null
    val dir = claim.direction
    return List(reals.size + ints.size) { index ->
        val coordinate = if (index < reals.size) {
            SourceCoordinate(SourceCoordinate.Kind.Real, index)
        } else {
            SourceCoordinate(SourceCoordinate.Kind.Integer, index - reals.size)
        }
        dir[coordinate] ?: BigFraction.ZERO
    }
}

private fun OpenTheoryOptimum.optimumTurn(): BlockTurn = when (this) {
    is OpenTheoryOptimum.Infeasible -> BlockTurn("UNSAT", stats, refutes = true)
    is OpenTheoryOptimum.Unbounded -> BlockTurn("UNBOUNDED", stats, witness)
    is OpenTheoryOptimum.Optimal -> BlockTurn("OPTIMAL", stats, assignment, gapBound ?: value)
    is OpenTheoryOptimum.Bounded -> BlockTurn(
        if (incumbent == null) "UNKNOWN" else "BEST_FOUND",
        stats,
        incumbent,
        linearResult?.bound?.takeIf {
            it.scope.condition == SourceCondition() && it.scope.objective?.sense == ObjectiveSense.MINIMIZE
        }?.rationalBound,
        reason,
    )
    is OpenTheoryOptimum.ExactOptimal -> BlockTurn("UNKNOWN", stats, reason = TerminationReason.RepresentationDeclined)
}

// The real columns of the source come first, then its integer columns, as in the block's own direction.
private fun IndependentSourceProjection.liftDirection(local: List<BigFraction>): List<BigFraction> {
    val lifted = MutableList(source.numRealVars + source.numIntVars) { BigFraction.ZERO }
    reals.forEachIndexed { k, id -> lifted[id] = local[k] }
    ints.forEachIndexed { k, id -> lifted[source.numRealVars + id] = local[reals.size + k] }
    return lifted
}

internal fun mergeOpenFactorGroups(batch: List<IntArray>): IntArray {
    var total = 0
    for (group in batch) total += group.size
    val merged = IntArray(total)
    var pos = 0
    for (group in batch) {
        group.copyInto(merged, pos)
        pos += group.size
    }
    return merged
}

private fun mergeBlockPresolve(left: PresolveStats?, right: PresolveStats?): PresolveStats? = when {
    left == null -> right
    right == null -> left
    else -> PresolveStats(
        passes = (left.passes + right.passes).distinct(),
        constraintsRemoved = left.constraintsRemoved + right.constraintsRemoved,
        infeasible = left.infeasible || right.infeasible,
        lpHarvest = right.lpHarvest ?: left.lpHarvest,
        lpStats = left.lpStats.mergedWith(right.lpStats),
        bakeElapsed = left.bakeElapsed + right.bakeElapsed,
        effort = run {
            val leftEffort = left.effort
            val rightEffort = right.effort
            when {
                leftEffort == null -> rightEffort
                rightEffort == null -> leftEffort
                // Shared PresolveBudget snapshots are cumulative across blocks; only per-block elapsed sums.
                else -> rightEffort.copy(elapsed = leftEffort.elapsed + rightEffort.elapsed)
            }
        },
        componentProofRefuted = left.componentProofRefuted || right.componentProofRefuted,
        modelSignature = null,
    )
}
