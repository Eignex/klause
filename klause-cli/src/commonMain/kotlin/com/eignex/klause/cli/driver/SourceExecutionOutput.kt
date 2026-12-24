package com.eignex.klause.cli.driver

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.asArithmetic
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.stats.LpStats
import com.eignex.util.process.printErrorLine
import kotlin.time.Duration

internal fun solveCapturedSource(
    solvable: Solvable,
    rendering: SourceRendering.ExactSource,
    context: RunContext,
    output: OutputProtocol,
    publication: ArithmeticPublication,
    controls: SourceExecutionRequest,
    budgetSpent: (Boolean) -> Boolean,
) {
    if (controls.prepareOnly) {
        val preparation = SourceSetup.execute(controls).evidence as NativeEvidence.Preparation
        val prepared = preparation.result
        printPresolved(
            preparation.originalProblem, prepared.model, prepared.stats, preparation.elapsed,
            loadElapsedMs = null, constructionBakeElapsed = Duration.ZERO,
        )
        printErrorLine("  open sides closed: ${prepared.closedSides}")
        controls.presolveBudget?.let { printErrorLine("  work: ${it.spent()} of ${it.allowance}") }
        if (prepared.infeasible) printErrorLine("  preparation refuted the model")
        return
    }
    output.begin(solvable.optimize, solvable.maximize)
    val result = SourceSetup.execute(
        controls,
        SourceExecutionCallbacks(onLinearIncumbent = { accepted ->
            if (solvable.optimize) {
                publication.publish(accepted.value, accepted.version) {
                    rendering.render(OpenTheoryAssignment.Sampled(accepted.sample))
                }
            }
        }, onQuadraticIncumbent = { accepted ->
            publication.publish(SourceValue.Algebraic(accepted.incumbent.value), accepted.version) {
                rendering.render(polynomialAssignment(accepted.incumbent.sample))
            }
        }),
    )
    val statement = exactSourceStatement(result, rendering.render)
    reportResult(
        statement, output, publication, context.statistics, solvable.routingLpStats, solvable.routingElapsedMs,
        budgetSpent,
    )
    if (statement.kind.logsPreparationWork) controls.presolveBudget?.let { budget ->
        cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
            "presolve [open]: work ${budget.spent()} of ${budget.allowance}"
        }
    }
}

// Reports how a run ended, after the points it streamed: its last point, its verdict and its statistics.
internal fun reportResult(
    statement: ResultStatement,
    output: OutputProtocol,
    publication: ArithmeticPublication,
    statistics: Boolean = false,
    routingLpStats: LpStats = LpStats(),
    routingElapsedMs: Long = 0L,
    budgetSpent: (timedOut: Boolean) -> Boolean = { it },
) {
    val kind = statement.kind
    if (!kind.readsBudgetAfterLastPoint) sendVerdictContext(statement, output, budgetSpent)
    val published = statement.publishLastPoint?.invoke(publication)
    if (kind.readsBudgetAfterLastPoint) sendVerdictContext(statement, output, budgetSpent)
    val arithmetic = output.asArithmetic()
    statement.linearSourceResult?.let(arithmetic::onLinearSourceResult)
    if (kind.statesNativeOptimum && published != false) {
        statement.linearOptimum?.let(arithmetic::onLinearResult)
        statement.quadraticOptimum?.let { arithmetic.onQuadraticResult(null, it) }
    }
    val solutions = statement.finite?.solutions
        ?: if (statement.optimizes) publication.solutions else publication.witnesses
    output.onComplete(statement.verdict(published, solutions))
    if (!statistics) return
    if (kind.printsCountersFirst) output.onAllowanceStatistics(statement.counters)
    reportStatistics(statement, output, routingLpStats, routingElapsedMs, solutions)
    if (!kind.printsCountersFirst) output.onAllowanceStatistics(statement.counters)
}

private fun sendVerdictContext(
    statement: ResultStatement,
    output: OutputProtocol,
    budgetSpent: (timedOut: Boolean) -> Boolean,
) {
    val kind = statement.kind
    if (!kind.statesVerdictContext) return
    val timedOut = statement.stats.run.timedOut
    output.onVerdictContext(
        VerdictContext(
            budgetExhausted = when (kind.budget) {
                BudgetFlag.NEVER -> false
                BudgetFlag.ENGINE -> timedOut
                BudgetFlag.DEADLINE -> budgetSpent(timedOut)
            },
            terminationReason = when (kind.cause) {
                StatedCause.INCOMPLETE -> statement.reason
                StatedCause.PROOF -> statement.linearOptimum?.reason
                StatedCause.TIMEOUT -> TerminationReason.Timeout.takeIf { timedOut }
                StatedCause.RECORDED -> statement.finite?.recordedReason
            },
            completePool = statement.completePool.takeIf { kind.statesCompletePool },
        ),
    )
}

// `published` is absent when the run ended without a point of its own. A refused point leaves only what the run
// streamed before it.
private fun ResultStatement.verdict(published: Boolean?, solutions: Long): Verdict {
    finite?.let { return it.verdict }
    val feasible = if (optimizes) Verdict.BEST_FOUND else Verdict.SATISFIABLE
    val streamed = if (solutions > 0L) feasible else Verdict.UNKNOWN
    val claims = published ?: kind.claimsWithoutPoint
    return when (answer) {
        SourceAnswer.Infeasible -> Verdict.UNSATISFIABLE

        is SourceAnswer.Optimal -> if (claims) Verdict.OPTIMAL else streamed

        // The witness is reported like any other solution. The verdict beside it says that the objective reaches past
        // it without limit rather than that this is the best value found.
        is SourceAnswer.Unbounded -> if (claims) Verdict.UNBOUNDED else streamed

        is SourceAnswer.Limit -> if (claims) feasible else streamed

        is SourceAnswer.Satisfied, is SourceAnswer.Incumbent -> streamed

        is SourceAnswer.Undecided ->
            if (published == null && kind.forgetsStreamedPoints) Verdict.UNKNOWN else streamed

        SourceAnswer.Prepared, is SourceAnswer.Scored -> error("a source run ended without a source answer")
    }
}

private fun reportStatistics(
    statement: ResultStatement,
    output: OutputProtocol,
    routingLpStats: LpStats,
    routingElapsedMs: Long,
    solutions: Long,
) {
    val kind = statement.kind
    val engine = statement.stats
    val stats = engine.copy(
        ls = statement.incumbentObjective?.let { engine.ls.copy(incumbentObjective = it) } ?: engine.ls,
        lp = if (kind.countsRoutingLp) engine.lp.mergedWith(routingLpStats) else engine.lp,
        presolve = statement.preparation.takeIf { kind.statesPreparation } ?: engine.presolve,
    )
    val solveMs = statement.finite?.elapsedMs ?: engine.run.wallMs
    val preparationMs = if (!kind.countsPreparationTime) 0L
    else statement.preparation?.effort?.elapsed?.inWholeMilliseconds ?: 0L
    output.onStatistics(stats, solveMs + routingElapsedMs + preparationMs, solutions)
}
