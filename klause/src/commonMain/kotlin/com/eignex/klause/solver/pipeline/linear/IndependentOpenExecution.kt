package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.lp.LpTuning
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.BlockComposer
import com.eignex.klause.solver.execution.blockTurn
import com.eignex.klause.solver.execution.joinIndependentWitnesses
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.independentShare
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.open.refutedOpenExecution
import com.eignex.klause.solver.open.shortenDeadline
import com.eignex.klause.solver.open.withStats
import com.eignex.klause.solver.plan.componentSource
import com.eignex.klause.solver.source.IndependentOpenComponent
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.includingStop

internal fun checkIndependentComponents(
    projections: PreparedFactorProjections,
    components: List<IndependentOpenComponent>,
    params: TheoryParams,
    objective: LinearObjective?,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    fallback: (TheoryParams, PreparedFactorProjections?) -> OpenTheoryExecution,
): OpenTheoryExecution {
    val composer = BlockComposer(components.map { it.projection })
    require(components.all { it.projection.source === projections.problem })
    val shared = params.independentShare(components.size + 1)
    val stop = shared.cancellation.includingStop(shared.timeout)
    val refuted = composer.pass(halted = { stop() }) { index, remaining ->
        // The remainder of the source follows as one more part.
        val controls = shared.shortenDeadline(1.0 / (remaining + 1))
        OpenTheoryPipeline.engineFor(components[index].request, lpTuning).solve(controls).blockTurn()
    }
    if (refuted) return refutedOpenExecution(objective, composer.stats())
    val result = if (objective == null && composer.undecided.isEmpty() && !stop()) {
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
                val points = composer.points + (remainder to verdict.assignment)
                val joined = joinIndependentWitnesses(projections.problem, points, stop)
                OpenTheoryExecution.Satisfy(if (joined == null) {
                    OpenTheoryResult.Unknown(
                        if (stop()) shared.preparationStopReason(stop) else TerminationReason.Unsupported,
                        verdict.stats)
                } else OpenTheoryResult.Sat(joined, verdict.stats))
            } else partial
        }
    } else fallback(shared, null)
    return result.mapComponentStats { composer.stats(it) }
}

internal fun OpenTheoryExecution.mapComponentStats(merged: (SolveStats) -> SolveStats): OpenTheoryExecution {
    val result = this
    return when (result) {
        is OpenTheoryExecution.Satisfy ->
            OpenTheoryExecution.Satisfy(result.result.withStats(merged(result.result.stats)))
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
