package com.eignex.klause.solver.pipeline

import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.PreparedFactorProjections
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.EncoderDecline
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.includingStop
import kotlin.time.TimeSource

internal class IndependentOpenComponent(
    val projection: IndependentSourceProjection,
    val request: OpenTheoryRequest,
)

internal fun checkIndependentComponents(
    projections: PreparedFactorProjections,
    components: List<IndependentOpenComponent>,
    params: TheoryParams,
    objective: LinearObjective?,
    fallback: (TheoryParams, PreparedFactorProjections?) -> OpenTheoryExecution,
): OpenTheoryExecution {
    val started = TimeSource.Monotonic.markNow()
    require(components.all { it.projection.source === projections.problem })
    val shared = params.independentShare(components.size + 1)
    val stop = shared.cancellation.includingStop(shared.timeout)
    var stats = SolveStats.EMPTY
    val points = ArrayList<Pair<IndependentSourceProjection, OpenTheoryAssignment>>()
    for ((index, component) in components.withIndex()) {
        if (stop()) break
        val controls = shared.shortenDeadline(1.0 / (components.size + 1 - index))
        val result = OpenTheoryPipeline.engineFor(component.request).solve(controls)
        stats = stats.mergedWith(result.stats)
        if (result is OpenTheoryResult.Unsat) {
            stats = stats.copy(run = stats.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds))
            return if (objective == null) OpenTheoryExecution.Satisfy(OpenTheoryResult.Unsat(stats))
            else OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(stats))
        }
        if (result is OpenTheoryResult.Sat) points += component.projection to result.assignment
    }
    val result = if (objective == null && points.size == components.size && !stop()) {
        val retained = BooleanArray(projections.problem.numFactors) { true }
        for (component in components) for (index in component.projection.factors) retained[index] = false
        val remainder = projections.componentSource(retained.indices.filter { retained[it] }.toIntArray(), stop)
        if (remainder == null) {
            OpenTheoryExecution.Satisfy(OpenTheoryResult.Unknown(
                if (stop()) shared.preparationStopReason(stop) else TerminationReason.BudgetExhausted,
                SolveStats.EMPTY))
        } else {
            val partial = fallback(shared, remainder.selection)
            val verdict = (partial as OpenTheoryExecution.Satisfy).result
            if (verdict is OpenTheoryResult.Sat) {
                points += remainder to verdict.assignment
                val joined = joinIndependentWitnesses(projections.problem, points, stop)
                OpenTheoryExecution.Satisfy(if (joined == null) {
                    OpenTheoryResult.Unknown(
                        if (stop()) shared.preparationStopReason(stop) else TerminationReason.Unsupported,
                        verdict.stats)
                } else OpenTheoryResult.Sat(joined, verdict.stats))
            } else partial
        }
    } else fallback(shared, null)
    fun merged(other: SolveStats): SolveStats = stats.mergedWith(other).let {
        it.copy(run = it.run.copy(wallMs = started.elapsedNow().inWholeMilliseconds))
    }
    return result.mapComponentStats(::merged)
}

internal fun OpenTheoryExecution.mapComponentStats(merged: (SolveStats) -> SolveStats): OpenTheoryExecution {
    val result = this
    return when (result) {
        is OpenTheoryExecution.Satisfy -> OpenTheoryExecution.Satisfy(when (val verdict = result.result) {
            is OpenTheoryResult.Sat -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryResult.Unsat -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryResult.Unknown -> verdict.copy(stats = merged(verdict.stats))
        })
        is OpenTheoryExecution.Optimize -> OpenTheoryExecution.Optimize(when (val verdict = result.result) {
            is OpenTheoryOptimum.Optimal -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryOptimum.ExactOptimal -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryOptimum.Infeasible -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryOptimum.Unbounded -> verdict.copy(stats = merged(verdict.stats))
            is OpenTheoryOptimum.Bounded -> verdict.copy(stats = merged(verdict.stats))
        }, result.semantics).also { it.retainResultMetadata(result) }
    }
}

internal fun PreparedFactorProjections.independentOpenComponents(
    stop: ExecutionControl,
    acceptsFactor: (Int) -> Boolean = { true },
): List<IndependentOpenComponent>? {
    val connected = independentFactorGroups(stop) ?: return null
    if (connected.isEmpty()) return emptyList()
    val groups = connected.filter { indices -> indices.all { !stop() && acceptsFactor(it) } }
    if (stop()) return null
    if (groups.isEmpty()) return emptyList()
    val projections = projectBlocks(groups, stop, includeUnused = false) ?: return null
    val requests = ArrayList<IndependentOpenComponent>()
    for (component in projections) {
        if (stop()) return null
        val model = component.selection.problem
        val plan = model.componentPlan(component.selection, cancellation = stop)
        if (plan.encodingDecline == EncoderDecline.RESOURCE || stop()) return null
        if (plan.hasTheoryComponent) {
            requests += IndependentOpenComponent(component,
                OpenTheoryRequest(model, componentPlan = plan, presolveCancellation = stop))
        }
    }
    return requests
}

internal fun TheoryParams.independentShare(parts: Int): TheoryParams {
    require(parts > 0)
    fun Long.share(): Long = if (this == Long.MAX_VALUE) this else this / parts
    return copy(
        maxLeaves = maxLeaves.share(),
        openWorkLimit = openWorkLimit.share(),
        maxDecisions = maxDecisions.share(),
        maxFlips = maxFlips.share(),
        alnsIterations = if (alnsIterations == Int.MAX_VALUE) Int.MAX_VALUE else alnsIterations / parts,
        maxInstructions = maxInstructions?.share(),
        sourceLpWorkLimit = sourceLpWorkLimit.share(),
        sourceLpAllocationLimit = sourceLpAllocationLimit.share(),
        sourceLpOperations = if (sourceLpOperations == Int.MAX_VALUE) Int.MAX_VALUE else sourceLpOperations / parts,
    )
}

internal fun TheoryParams.shortenDeadline(fraction: Double): TheoryParams =
    if (fraction >= 1.0) this else copy(
        cancellation = cancellation.shorten(fraction),
        timeout = timeout.shorten(fraction),
    )
