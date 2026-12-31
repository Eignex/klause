package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.lp.relaxation.LpContinuousLocalSupport
import com.eignex.klause.portfolio.LocalSearchCatalog
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.SourcePublicationObserver
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.stats.SolveStats
import com.eignex.util.numbers.BigFraction

// A completion checks the working point. Only its source coordinates and source cost may leave the walk.
internal class NumericalOpenLocalSearch(
    private val model: LocalSearchModel,
    private val params: LocalSearchParams,
    private val completion: CandidateCompletion,
    private val tuning: LocalSearchTuning,
    private val original: (Sample) -> Sample,
    private val stopped: () -> TerminationReason,
    private val nonlinear: Boolean = false,
) {
    private fun engine(optimizing: Boolean) = LocalSearchCatalog.leadRecipe(
        model.problem, optimizing, preferNonlinear = nonlinear,
    ).engine(model, completion, tuning, LpContinuousLocalSupport)

    fun satisfy(): OpenTheoryResult {
        val result = engine(false).solve(params, warm = null)
        check(result !is SolveResult.Unsat)
        return result.openResult(
            assignment = { OpenTheoryAssignment.Sampled(original(it)) },
            reason = { if (it == TerminationReason.Cancelled) stopped() else it },
        )
    }

    fun optimize(
        objective: LinearObjective,
        onAccepted: ((SourceIncumbentPublication) -> Unit)?,
        sourceValue: (BigFraction) -> SourceValue,
        minimized: (Sample) -> BigFraction? = objective::evaluateExact,
    ): OpenTheoryExecution.Optimize {
        val publication = SourcePublicationObserver(onAccepted)
        var best: BigFraction? = null
        var stats = SolveStats.EMPTY
        var reason = TerminationReason.BudgetExhausted
        return publication.execute {
            for (result in engine(true).improvements(objective, params)) {
                stats = result.stats
                reason = when (result) {
                    is MinimizeResult.BestFound -> result.reason
                    is MinimizeResult.Unknown -> result.reason
                    else -> error("an open walk cannot prove an optimum or exclude points")
                }
                val sample = result.assignment ?: continue
                val value = minimized(sample) ?: continue
                if (best?.let { value >= it } == true) continue
                best = value
                publication.accepted(original(sample), sourceValue(value))
            }
            val point = publication.latest?.sample?.let { OpenTheoryAssignment.Sampled(it) }
            val termination = if (reason == TerminationReason.Cancelled) stopped() else reason
            OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(point, best, termination, stats),
                OpenEvidence(publication = publication.latest),
            )
        }
    }
}
