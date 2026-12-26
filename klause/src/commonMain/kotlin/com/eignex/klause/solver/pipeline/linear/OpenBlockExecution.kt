package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.bnb.BnbTuning
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.portfolio.finiteObjectiveBound
import com.eignex.klause.presolve.composeBlockModelSignatures
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryRequest
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SharedTheoryBudget
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.shortenDeadline
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.IndependentLayout
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.admission
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.objective
import com.eignex.klause.solver.plan.preparedWithComponents
import com.eignex.klause.solver.plan.projectBlocks
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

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
    bnbTuning: BnbTuning = BnbTuning.DEFAULT,
    localSearchTuning: LocalSearchTuning = LocalSearchTuning.DEFAULT,
    backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
): OpenTheoryExecution? {
    val stop = params.cancellation.includingStop(params.timeout)
    // An unattained infimum needs a checked approach in the original source scope.
    if (values?.context?.allPremises { _, premise -> !premise.inequality.strict && !stop() } == false) return null
    val objective = request.minimizedObjective
    val groups = compactOpenGroups(layout.groups, request.model, objective)
    if (groups.size < 2) return null
    val projected = layout.selection.projectBlocks(groups, stop) ?: return null
    fun hasObjective(block: IndependentSourceProjection): Boolean {
        if (objective == null) return false
        return block.bools.any { objective.boolWeightValues.getOrElse(it) { 0L } != 0L } ||
            block.ints.any { objective.intCoefficientValues.getOrElse(it) { 0L } != 0L } ||
            block.reals.any { objective.realCoefficientValues.getOrElse(it) { 0.0 } != 0.0 }
    }
    val blocks = projected.sortedWith(
        compareBy<IndependentSourceProjection>(
            { if (hasObjective(it)) 1 else 0 },
            { it.bools.size + it.ints.size + it.reals.size },
            { it.factors.size },
        ),
    )
    val targets = blocks.map { block ->
        val model = block.selection.problem
        val selected = model.componentPlan(block.selection, cancellation = stop)
        if (stop() || selected.encodingDecline == EncoderDecline.RESOURCE) return null
        val blockObjective = if (hasObjective(block)) objective?.let(block::objective) else null
        if (selected.theoryPipeline == ProblemPipeline.FINITE_CP && blockObjective == null &&
            engine != FiniteEngine.LOCAL_SEARCH && engine != FiniteEngine.ALNS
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
    return composeOpenBlocks(request, layout, params, blocks, values, publication) { index, controls ->
        when (val target = targets[index]) {
            is OpenBlockTarget.Finite -> solveIndependentFinite(
                target.selection, controls, backtrackTuning, lpTuning,
            )
            is OpenBlockTarget.Open -> OpenTheoryPipeline.execute(
                target.request, controls, engine, cores, null, bnbTuning, localSearchTuning, backtrackTuning,
                lpTuning,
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
): OpenTheoryExecution {
    val started = TimeSource.Monotonic.markNow()
    val stop = params.cancellation.includingStop(params.timeout)
    val objective = request.minimizedObjective
    val budget = SharedTheoryBudget(params)
    val points = ArrayList<Pair<IndependentSourceProjection, OpenTheoryAssignment>>()
    val outcomes = ArrayList<String>()
    val blockSignatures = ArrayList<String?>(blocks.size)
    var stats = SolveStats.EMPTY
    var presolve: PresolveStats? = null
    var reason: TerminationReason? = null
    var lower = objective?.let { BigFraction.ofLong(it.constant) }
    var ray = false
    var direction: List<BigFraction>? = null
    fun report() = stats.copy(
        run = stats.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds),
        presolve = (presolve ?: PresolveStats()).copy(
            modelSignature = composeBlockModelSignatures(blockSignatures),
            components = layout.stats.copy(outcomes = outcomes.toList()),
        ),
    )
    for (index in blocks.indices) {
        if (stop()) break
        val block = blocks[index]
        val remaining = blocks.size - index
        val controls = budget.nextShare(remaining)
            .shortenDeadline(1.0 / remaining, OPEN_BLOCK_MIN_DEADLINE)
            .copy(nodeBudget = params.nodeBudget?.trackedChild())
        when (val result = solve(index, controls)) {
            is OpenTheoryExecution.Satisfy -> {
                budget.debit(controls, result.result.stats)
                stats = stats.mergedWith(result.result.stats)
                presolve = mergeBlockPresolve(presolve, result.result.stats.presolve)
                blockSignatures.add(result.result.stats.presolve?.modelSignature)
                when (val solved = result.result) {
                    is OpenTheoryResult.Unsat -> {
                        outcomes.add("UNSAT")
                        return if (objective == null) OpenTheoryExecution.Satisfy(OpenTheoryResult.Unsat(report()))
                        else OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(report()))
                    }
                    is OpenTheoryResult.Sat -> {
                        outcomes.add(if (objective == null) "SAT" else "OPTIMAL")
                        points.add(block to solved.assignment)
                    }
                    is OpenTheoryResult.Unknown -> {
                        outcomes.add("UNKNOWN")
                        reason = solved.reason
                        lower = null
                    }
                }
            }
            is OpenTheoryExecution.Optimize -> {
                budget.debit(controls, result.result.stats)
                stats = stats.mergedWith(result.result.stats)
                presolve = mergeBlockPresolve(presolve, result.result.stats.presolve)
                blockSignatures.add(result.result.stats.presolve?.modelSignature)
                val bound = when (val solved = result.result) {
                    is OpenTheoryOptimum.Infeasible -> {
                        outcomes.add("UNSAT")
                        return OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(report()))
                    }
                    is OpenTheoryOptimum.Unbounded -> {
                        outcomes.add("UNBOUNDED")
                        ray = true
                        result.evidence.recessionDirection?.let { local ->
                            val n = request.model.numRealVars
                            val lifted = MutableList(n + request.model.numIntVars) { BigFraction.ZERO }
                            block.reals.forEachIndexed { k, id -> lifted[id] = local[k] }
                            block.ints.forEachIndexed { k, id -> lifted[n + id] = local[block.reals.size + k] }
                            direction = lifted
                        }
                        points.add(block to solved.witness)
                        null
                    }
                    is OpenTheoryOptimum.Optimal -> {
                        outcomes.add("OPTIMAL")
                        points.add(block to solved.assignment)
                        solved.gapBound ?: solved.value
                    }
                    is OpenTheoryOptimum.Bounded -> {
                        outcomes.add(if (solved.incumbent == null) "UNKNOWN" else "BEST_FOUND")
                        reason = solved.reason
                        solved.incumbent?.let { points.add(block to it) }
                        finiteObjectiveBound(solved.linearResult?.bound, mapping = null)?.value
                    }
                    is OpenTheoryOptimum.ExactOptimal -> {
                        outcomes.add("UNKNOWN")
                        reason = TerminationReason.RepresentationDeclined
                        null
                    }
                }
                lower = if (lower != null && bound != null) lower + bound else null
            }
        }
    }
    val joined = if (points.size == blocks.size && !params.cancellation()) {
        joinIndependentWitnesses(request.model, points, params.cancellation)
    } else null
    val incomplete = if (stop()) params.preparationStopReason(stop) else reason ?: TerminationReason.BudgetExhausted
    if (objective == null) {
        return OpenTheoryExecution.Satisfy(if (joined == null) OpenTheoryResult.Unknown(incomplete, report())
        else OpenTheoryResult.Sat(joined, report()))
    }
    val sample = joined?.toSample(request.model)
    val value = sample?.let { objective.evaluateExact(it) }
    if (sample != null) values?.publish(sample, publication)
    val result = when {
        joined == null || value == null -> OpenTheoryOptimum.Bounded(null, null, incomplete, report())
        ray -> OpenTheoryOptimum.Unbounded(joined, value, report())
        lower != null && request.gapTolerance.closesGap(value, lower) ->
            OpenTheoryOptimum.Optimal(joined, value, report(), gapBound = lower.takeIf { it < value })
        else -> OpenTheoryOptimum.Bounded(joined, value, incomplete, report())
    }
    return OpenTheoryExecution.Optimize(result, OpenEvidence(
        publication = publication.latest,
        componentBound = lower.takeIf { outcomes.size == blocks.size },
        recessionDirection = direction,
    ))
}

private fun compactOpenGroups(
    groups: List<IntArray>,
    model: Problem,
    objective: LinearObjective?,
): List<IntArray> {
    if (objective == null) return compactTinyOpenGroups(groups)
    val satBatch = ArrayList<IntArray>()
    val optGroups = ArrayList<IntArray>()
    for (group in groups) {
        if (openGroupHasObjective(group, model, objective)) optGroups.add(group) else satBatch.add(group)
    }
    val compacted = ArrayList<IntArray>()
    addOpenBatch(compacted, satBatch)
    compacted.addAll(compactTinyOpenGroups(optGroups))
    return compacted
}

private fun compactTinyOpenGroups(groups: List<IntArray>): List<IntArray> {
    if (groups.size <= OPEN_BLOCK_COMPACTION_MIN_GROUPS) return groups
    val compacted = ArrayList<IntArray>()
    val smallBatch = ArrayList<IntArray>()
    for (group in groups) {
        if (group.size <= OPEN_BLOCK_TINY_MAX_FACTORS) smallBatch.add(group) else compacted.add(group)
    }
    addOpenBatch(compacted, smallBatch)
    return compacted
}

private fun addOpenBatch(target: MutableList<IntArray>, batch: List<IntArray>) {
    if (batch.size > 1) target.add(mergeOpenFactorGroups(batch)) else target.addAll(batch)
}

private fun mergeOpenFactorGroups(batch: List<IntArray>): IntArray {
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

private fun openGroupHasObjective(group: IntArray, model: Problem, objective: LinearObjective): Boolean {
    for (fi in group) {
        val factor = model.factors[fi]
        if (factor.boolVars.any { objective.boolWeightValues.getOrElse(it) { 0L } != 0L } ||
            factor.intVars.any { objective.intCoefficientValues.getOrElse(it) { 0L } != 0L } ||
            factor.variables.reals.any { objective.realCoefficientValues.getOrElse(it) { 0.0 } != 0.0 }
        ) {
            return true
        }
    }
    return false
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
        effort = when {
            left.effort == null -> right.effort
            right.effort == null -> left.effort
            // Shared PresolveBudget snapshots are cumulative across blocks; only per-block elapsed sums.
            else -> right.effort.copy(elapsed = left.effort.elapsed + right.effort.elapsed)
        },
        componentProofRefuted = left.componentProofRefuted || right.componentProofRefuted,
        modelSignature = null,
    )
}
