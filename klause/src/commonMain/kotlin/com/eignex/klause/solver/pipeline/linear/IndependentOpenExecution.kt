package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.lp.engine.LpEngineTuning
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.independentShare
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.shortenDeadline
import com.eignex.klause.solver.plan.IndependentSourceProjection
import com.eignex.klause.solver.plan.componentSource
import com.eignex.klause.solver.source.IndependentOpenComponent
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.includingStop
import kotlin.time.TimeSource

internal fun checkIndependentComponents(
    projections: PreparedFactorProjections,
    components: List<IndependentOpenComponent>,
    params: TheoryParams,
    objective: LinearObjective?,
    lpEngineTuning: LpEngineTuning = LpEngineTuning.DEFAULT,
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
        val result = OpenTheoryPipeline.engineFor(component.request, lpEngineTuning).solve(controls)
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
        is OpenTheoryExecution.Optimize -> {
            val counted = when (val verdict = result.result) {
                is OpenTheoryOptimum.Optimal -> verdict.copy(stats = merged(verdict.stats))
                is OpenTheoryOptimum.ExactOptimal -> verdict.copy(stats = merged(verdict.stats))
                is OpenTheoryOptimum.Infeasible -> verdict.copy(stats = merged(verdict.stats))
                is OpenTheoryOptimum.Unbounded -> verdict.copy(stats = merged(verdict.stats))
                is OpenTheoryOptimum.Bounded -> verdict.copy(stats = merged(verdict.stats))
            }
            OpenTheoryExecution.Optimize(counted, result.evidence, result.semantics)
        }
    }
}
