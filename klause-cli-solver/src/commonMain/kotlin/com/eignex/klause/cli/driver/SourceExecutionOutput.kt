package com.eignex.klause.cli.driver

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.output.boundDirection
import com.eignex.klause.cli.output.formatNumber
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceConclusion
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.RouteWork
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.theory.PolynomialTheoryStats
import com.eignex.klause.solver.theory.QuadraticOptimizationExecution
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.stats.LpStats
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.util.process.printErrorLine
import kotlin.time.Duration

internal fun SourceReport.solveCapturedSource(
    solvable: Solvable.ExactSource,
    context: RunContext,
    controls: SourceExecutionRequest,
) {
    if (controls.prepareOnly) {
        val preparation = SourceSetup.execute(controls).evidence as NativeEvidence.Preparation
        val prepared = preparation.result
        printPresolved(
            preparation.originalProblem, prepared.model, prepared.stats, preparation.elapsed,
            loadElapsedMs = null, constructionBakeElapsed = Duration.ZERO,
        )
        printErrorLine("  open sides closed: ${prepared.closedSides}")
        controls.presolveBudget?.let {
            val ceiling = if (it.isBounded) " of ${it.allowance}" else ""
            printErrorLine("  work: ${it.spent()}$ceiling")
        }
        if (prepared.infeasible) printErrorLine("  preparation refuted the model")
        return
    }
    output.begin(solvable.optimize, solvable.maximize)
    val result = SourceSetup.execute(
        controls,
        SourceExecutionCallbacks(onLinearIncumbent = { accepted ->
            if (solvable.optimize) {
                publication.publish(accepted.value, accepted.version) {
                    solvable.render(OpenTheoryAssignment.Sampled(accepted.sample))
                }
            }
        }, onQuadraticIncumbent = { accepted ->
            publication.publish(SourceValue.Algebraic(accepted.incumbent.value), accepted.version) {
                solvable.render(OpenTheoryAssignment.Sampled(accepted.incumbent.sample))
            }
        }),
    )
    exact(result, solvable.render)
    logPreparationWork(context, controls.presolveBudget)
}

internal fun logPreparationWork(context: RunContext, budget: PresolveBudget?) {
    if (budget == null) return
    cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
        val ceiling = if (budget.isBounded) " of ${budget.allowance}" else ""
        "presolve: work ${budget.spent()}$ceiling"
    }
}

@InternalKlauseApi
interface SolverOutputProtocol : OutputProtocol {
    fun onQuadraticResult(result: QuadraticOptimizationResult) {}
    fun onLinearSourceResult(result: SourceExecutionResult) {}
}

// The same publication tracks streamed and terminal points, including a refused last point.
@InternalKlauseApi
class SourceReport(
    val output: OutputProtocol,
    private val clock: RunClock,
    private val statistics: Boolean = false,
    private val routingLpStats: LpStats = LpStats(),
    val publication: ArithmeticPublication = ArithmeticPublication(output),
    private val budgetSpent: (Boolean) -> Boolean = { it },
) {
    fun exact(result: SourceExecutionResult, render: (OpenTheoryAssignment) -> String) {
        val evidence = result.evidence
        val open = (evidence as? NativeEvidence.Open)?.execution
        val quadratic = (evidence as? NativeEvidence.Quadratic)?.execution
        val optimization = open as? OpenTheoryExecution.Optimize
        context(result.stats, result.reason, result.completeSearchAdmitted)
        val published = when (evidence) {
            is NativeEvidence.Open -> when (val execution = evidence.execution) {
                is OpenTheoryExecution.Satisfy -> (result.answer as? SourceAnswer.Satisfied)?.let {
                    publication.publishWitness(render(it.point))
                    true
                }
                is OpenTheoryExecution.Optimize -> publishOptimum(execution, result.answer, render)
            }
            is NativeEvidence.Quadratic -> evidence.execution.publishLast(render)
            is NativeEvidence.Finite -> error("finite source execution requires its finite renderer")
            is NativeEvidence.Preparation -> error("preparation diagnostics require their diagnostic renderer")
            null -> null
        }
        if (published != false) {
            if (quadratic != null) {
                (output.unwrap() as? SolverOutputProtocol)?.onQuadraticResult(quadratic.result)
                val limit = quadratic.result as? QuadraticOptimizationResult.UnattainedLimit
                if (limit != null) {
                    output.onUnattainedLimit(SourceValue.Algebraic(limit.bound.value), limit.bound.strict)
                }
            } else {
                (result.answer as? SourceAnswer.Limit)?.let {
                    output.onUnattainedLimit(it.bound.value, it.bound.strict)
                }
            }
        }
        val solutions = complete(result.answer, optimization != null || quadratic != null, published)
        if (statistics) {
            val counters = quadratic?.counters() ?: if (open != null) result.work?.counters() else null
            reportStatistics(result.stats, solutions, counters.orEmpty(), result.preparationStats)
        }
    }

    private fun publishOptimum(
        execution: OpenTheoryExecution.Optimize,
        answer: SourceAnswer,
        render: (OpenTheoryAssignment) -> String,
    ): Boolean? {
        val receipt = execution.acceptedIncumbent ?: return publishAnswer(answer, render)
        return publication.publish(receipt.value, receipt.version) {
            render(OpenTheoryAssignment.Sampled(receipt.sample))
        }
    }

    private fun QuadraticOptimizationExecution.publishLast(render: (OpenTheoryAssignment) -> String): Boolean? {
        val receipt = acceptedIncumbent
        val point = receipt?.incumbent
            ?: (result as? QuadraticOptimizationResult.WithIncumbent)?.incumbent ?: return null
        return publication.publish(SourceValue.Algebraic(point.value), receipt?.version) {
            render(OpenTheoryAssignment.Sampled(point.sample))
        }
    }

    private fun publishAnswer(
        answer: SourceAnswer,
        render: (OpenTheoryAssignment) -> String,
    ): Boolean? = when (answer) {
        is SourceAnswer.Optimal -> publication.publish(answer.value) { render(answer.point) }
        is SourceAnswer.Limit -> publication.publish(answer.value) { render(answer.point) }
        is SourceAnswer.Unbounded -> publication.publish(answer.value) { render(answer.point) }
        is SourceAnswer.Incumbent -> publication.publish(answer.value) { render(answer.point) }
        is SourceAnswer.Satisfied -> false
        is SourceAnswer.Scored, SourceAnswer.Prepared, SourceAnswer.Infeasible, is SourceAnswer.Undecided -> null
    }

    fun linearSource(result: SourceExecutionResult, optimizes: Boolean, numerical: Boolean,
        publish: (LinearSourceWitness) -> Boolean) {
        val source = result.linearSource
        context(result.stats, result.reason, result.completeSearchAdmitted)
        val published = source?.incumbent?.let(publish)
        (output.unwrap() as? SolverOutputProtocol)?.onLinearSourceResult(result)
        if (source != null && source.conclusion == LinearSourceConclusion.OPTIMAL) {
            source.gapBound?.let { gap ->
                output.onObjectiveGapBound(source.source.objective?.sense ?: ObjectiveSense.MINIMIZE, gap)
            }
        }
        val solutions = complete(result.answer, source != null && optimizes, published)
        if (statistics) {
            reportStatistics(result.stats, solutions, source?.counters(numerical).orEmpty(), result.preparationStats,
                source?.let { it.incumbent?.objective?.toDouble() ?: Double.NaN })
        }
    }

    fun finite(result: SourceExecutionResult, outcome: FiniteSolveOutcome.Completed, stats: SolveStats,
        incumbentObjective: Double?) {
        context(stats, result.reason, result.completeSearchAdmitted)
        output.onComplete(outcome.verdict.toCliVerdict())
        reportStatistics(stats, outcome.solutions, incumbentObjective = incumbentObjective)
    }

    fun context(stats: SolveStats, reason: TerminationReason?, completePool: Boolean?) {
        output.onVerdictContext(VerdictContext(budgetSpent(stats.run.timedOut), reason, completePool))
    }

    fun complete(answer: SourceAnswer, optimizes: Boolean = false, published: Boolean? = null): Long {
        val solutions = if (optimizes) publication.solutions else publication.witnesses
        output.onComplete(answer.verdict(optimizes, published, solutions))
        return solutions
    }

    fun reportStatistics(engine: SolveStats, solutions: Long, counters: List<Pair<String, String>> = emptyList(),
        preparation: PresolveStats? = null, incumbentObjective: Double? = null) {
        if (!statistics) return
        // Structured output writes its record with the common statistics, so counters sent later would be lost.
        output.onAllowanceStatistics(counters)
        val stats = engine.copy(
            ls = incumbentObjective?.let { engine.ls.copy(incumbentObjective = it) } ?: engine.ls,
            lp = engine.lp.mergedWith(routingLpStats),
            presolve = preparation ?: engine.presolve,
        )
        output.onStatistics(stats, clock.times(), solutions)
    }
}

// `published` is absent when the run ended without a point of its own. A refused point leaves only what the run
// streamed before it.
private fun SourceAnswer.verdict(optimizes: Boolean, published: Boolean?, solutions: Long): Verdict {
    val feasible = if (optimizes) Verdict.BEST_FOUND else Verdict.SATISFIABLE
    val streamed = if (solutions > 0L) feasible else Verdict.UNKNOWN
    val claims = published == true
    return when (this) {
        SourceAnswer.Infeasible -> Verdict.UNSATISFIABLE

        is SourceAnswer.Optimal -> if (claims) Verdict.OPTIMAL else streamed

        // The witness is reported like any other solution. The verdict beside it says that the objective reaches past
        // it without limit rather than that this is the best value found.
        is SourceAnswer.Unbounded -> if (claims) Verdict.UNBOUNDED else streamed

        is SourceAnswer.Limit -> if (claims) feasible else streamed

        is SourceAnswer.Satisfied, is SourceAnswer.Incumbent, is SourceAnswer.Undecided -> streamed

        SourceAnswer.Prepared, is SourceAnswer.Scored -> error("a source run ended without a source answer")
    }
}

private fun RouteWork.counters(): List<Pair<String, String>> = when (this) {
    is RouteWork.Polynomial ->
        stats.workCounters() + stats.dyadicCounters() + resourceCounter("nraResource", resource?.name)

    is RouteWork.Transcendental -> listOf("transcendentalWork" to workSpent.toString()) +
        resourceCounter("transcendentalResource", "RepresentationLimit".takeIf { representationDeclined })
}

private fun QuadraticOptimizationExecution.counters(): List<Pair<String, String>> =
    polynomialStats.workCounters() + listOf(
        "quadraticNumericalWork" to numericalWork.toString(),
        "quadraticNativeWork" to nativeWork.toString(),
    ) + polynomialStats.dyadicCounters() + resourceCounter("quadraticResource", resource?.name)

private fun PolynomialTheoryStats.workCounters(): List<Pair<String, String>> = listOf(
    "nraWork" to workSpent.toString(),
    "nraProjectedPolynomials" to projectedPolynomials.toString(),
    "nraLiftedCells" to liftedCells.toString(),
)

private fun PolynomialTheoryStats.dyadicCounters(): List<Pair<String, String>> = listOfNotNull(
    dyadicAttempts?.let { "nraDyadicAttempts" to it.toString() },
    dyadicBases?.let { "nraDyadicBases" to it.toString() },
    coupledWorkDeclines?.let { "nraCoupledWorkDeclines" to it.toString() },
    dyadicPreExtractionDeclines?.let { "nraDyadicPreExtractionDeclines" to it.toString() },
)

private fun resourceCounter(key: String, resource: String?): List<Pair<String, String>> =
    listOfNotNull(resource?.let { key to it })

private fun LinearSourceOutcome.counters(numerical: Boolean): List<Pair<String, String>> =
    nativeObjectiveBound?.let { bound ->
        listOf(
            "nativeObjectiveBound" to
                if (numerical) formatNumber(bound.value, numerical = true) else bound.value.toString(),
            "nativeObjectiveBoundDirection" to bound.sense.boundDirection,
            "nativeObjectiveBoundStrict" to bound.strict.toString(),
            "nativeObjectiveBoundScope" to if (bound.toleranceEnvelope) "absolute-tolerance-envelope" else "source",
        )
    }.orEmpty() + listOf(
        "sourceConclusion" to conclusion.name.lowercase(),
        "nativeConclusion" to nativeConclusion.name.lowercase(),
        "nativeClaimsUnrestricted" to nativeClaimsUnrestricted.toString(),
        "sourceObjectiveScale" to objectiveScale.toString(),
    )

private fun FiniteSolveVerdict.toCliVerdict(): Verdict = when (this) {
    FiniteSolveVerdict.SAT -> Verdict.SATISFIABLE
    FiniteSolveVerdict.UNSAT -> Verdict.UNSATISFIABLE
    FiniteSolveVerdict.UNKNOWN -> Verdict.UNKNOWN
    FiniteSolveVerdict.OPTIMAL -> Verdict.OPTIMAL
    FiniteSolveVerdict.BEST_FOUND -> Verdict.BEST_FOUND
    FiniteSolveVerdict.UNBOUNDED -> Verdict.UNBOUNDED
}
