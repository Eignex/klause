package com.eignex.klause.cli.driver

import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.reportLinearOptimization
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryOptimum
import com.eignex.klause.solver.result.LpStats
import com.eignex.util.numbers.BigFraction

internal fun reportOpenTheoryOptimum(
    execution: OpenTheoryExecution.Optimize,
    maximize: Boolean,
    render: (OpenTheoryAssignment) -> String,
    statistics: Boolean,
    output: OutputProtocol,
    routingLpStats: LpStats,
    routingElapsedMs: Long,
    completePool: Boolean? = null,
    publication: ArithmeticPublication,
    budgetExhausted: (Boolean) -> Boolean,
) {
    val result = execution.result
    val receipt = execution.acceptedIncumbent
    result.linearResult?.let { linear ->
        reportLinearOptimization(
            linear, { render(OpenTheoryAssignment.Sampled(it)) }, output, publication,
            statistics, routingElapsedMs, completePool, routingLpStats, budgetExhausted, receipt,
        )
        return
    }
    val resultStats = result.stats.copy(lp = result.stats.lp.mergedWith(routingLpStats))

    fun solution(assignment: OpenTheoryAssignment?, value: BigFraction?): Boolean {
        receipt?.let {
            return publication.publish(it.value, it.version) { render(OpenTheoryAssignment.Sampled(it.sample)) }
        }
        val signed = if (maximize) value?.negated() else value
        return if (assignment != null && signed != null) {
            publication.publish(SourceValue.Rational(signed)) { render(assignment) }
        } else {
            false
        }
    }

    fun complete(verdict: Verdict, accepted: Boolean) {
        output.onComplete(
            if (accepted) {
                verdict
            } else if (publication.solutions > 0L) {
                Verdict.BEST_FOUND
            } else {
                Verdict.UNKNOWN
            },
        )
    }
    output.onVerdictContext(
        VerdictContext(
            budgetExhausted = budgetExhausted(resultStats.run.timedOut),
            terminationReason = (result as? OpenTheoryOptimum.Bounded)?.reason,
            completePool = completePool,
        ),
    )
    when (result) {
        is OpenTheoryOptimum.Optimal -> {
            complete(Verdict.OPTIMAL, solution(result.assignment, result.value))
        }

        is OpenTheoryOptimum.ExactOptimal -> {
            val accepted = if (receipt == null) publication.publish(result.value) { render(result.assignment) }
            else solution(result.assignment, null)
            complete(Verdict.OPTIMAL, accepted)
        }

        is OpenTheoryOptimum.Infeasible -> output.onComplete(Verdict.UNSATISFIABLE)

        // The witness is reported like any other solution: it is one, and the verdict beside it says the
        // objective reaches past it without limit rather than that this is the best value found.
        is OpenTheoryOptimum.Unbounded -> {
            complete(Verdict.UNBOUNDED, solution(result.witness, result.value))
        }

        is OpenTheoryOptimum.Bounded -> {
            val incumbent = result.incumbent
            if (incumbent == null) {
                if (receipt == null) {
                    output.onComplete(Verdict.UNKNOWN)
                } else {
                    complete(Verdict.BEST_FOUND, solution(null, null))
                }
            } else {
                complete(Verdict.BEST_FOUND, solution(incumbent, result.value))
            }
        }
    }
    if (statistics) {
        output.onStatistics(resultStats, resultStats.run.wallMs + routingElapsedMs, publication.solutions)
    }
}
