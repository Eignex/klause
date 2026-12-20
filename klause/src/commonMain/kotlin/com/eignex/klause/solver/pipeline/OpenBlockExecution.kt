package com.eignex.klause.solver.pipeline

import com.eignex.klause.solver.objective.closesGap
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.includingStop
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal fun solveOpenBlocks(
    request: OpenTheoryRequest,
    layout: IndependentLayout,
    params: TheoryParams,
    engine: FiniteEngine,
    cores: Int,
    values: OpenSourceObjective?,
    publication: SourcePublicationObserver,
): OpenTheoryExecution? {
    val stop = params.cancellation.includingStop(params.timeout)
    // An unattained infimum needs a checked approach in the original source scope.
    if (values?.context?.allPremises { _, premise -> !premise.inequality.strict && !stop() } == false) return null
    val projected = layout.selection.projectBlocks(layout.groups, stop) ?: return null
    val objective = request.minimizedObjective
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
    val requests = blocks.map { block ->
        val model = block.selection.problem
        val selected = model.componentPlan(block.selection, cancellation = stop)
        val plan = if (selected.theoryPipeline == ProblemPipeline.FINITE_CP) {
            selected.forLinearConditions(model, retainEmptyTheory = true, cancellation = stop) ?: return null
        } else selected
        if (stop() || plan.theoryPipeline == ProblemPipeline.UNSUPPORTED_OPEN) return null
        val blockObjective = if (hasObjective(block)) objective?.let(block::objective) else null
        OpenTheoryRequest(model, blockObjective, componentPlan = plan,
            presolveConfig = request.presolveConfig, presolveCancellation = request.presolveCancellation,
            presolveBudget = request.presolveBudget, solutionSetSensitive = request.solutionSetSensitive)
    }
    return composeOpenBlocks(request, layout, params, blocks, values, publication) { index, controls ->
        OpenTheoryPipeline.execute(requests[index], controls, engine, cores)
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
    val shared = params.independentShare(blocks.size)
    val points = ArrayList<Pair<IndependentSourceProjection, OpenTheoryAssignment>>()
    val outcomes = ArrayList<String>()
    var stats = SolveStats.EMPTY
    var reason: TerminationReason? = null
    var lower = objective?.let { BigFraction.ofLong(it.constant) }
    var ray = false
    var direction: List<BigFraction>? = null
    fun report() = stats.copy(run = stats.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds),
        presolve = PresolveStats(components = layout.stats.copy(outcomes = outcomes.toList())))
    for (index in blocks.indices) {
        if (stop()) break
        val block = blocks[index]
        val controls = shared.copy(nodeBudget = params.nodeBudget?.trackedChild())
        when (val result = solve(index, controls)) {
            is OpenTheoryExecution.Satisfy -> {
                stats = stats.mergedWith(result.result.stats)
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
                stats = stats.mergedWith(result.result.stats)
                val bound = when (val solved = result.result) {
                    is OpenTheoryOptimum.Infeasible -> {
                        outcomes.add("UNSAT")
                        return OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(report()))
                    }
                    is OpenTheoryOptimum.Unbounded -> {
                        outcomes.add("UNBOUNDED")
                        ray = true
                        result.numericalRecessionDirection?.let { local ->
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
    return OpenTheoryExecution.Optimize(result).also {
        it.terminalValueMinimized = true
        if (outcomes.size == blocks.size) it.componentBound = lower
        it.numericalRecessionDirection = direction
        it.retainPublication(publication.latest)
    }
}
