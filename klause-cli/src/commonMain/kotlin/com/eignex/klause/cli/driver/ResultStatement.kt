package com.eignex.klause.cli.driver

import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.formatNumber
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.result.LinearOptimizationResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.LinearSourceOutcome
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats

// What a run states to its output, whichever route produced it. `ResultKind` selects what of it is printed.
internal class ResultStatement(
    val kind: ResultKind,
    val answer: SourceAnswer,
    val stats: SolveStats,
    // Why the answer is incomplete.
    val reason: TerminationReason? = null,
    val completePool: Boolean? = null,
    // Source preparation as the dispatcher observed it, which replaces the engine's own observation.
    val preparation: PresolveStats? = null,
    val optimizes: Boolean = false,
    // Publishes the point the run ended with and returns whether it is published. Absent when the run holds none.
    val publishLastPoint: ((ArithmeticPublication) -> Boolean)? = null,
    val linearOptimum: LinearOptimizationResult? = null,
    val quadraticOptimum: QuadraticOptimizationResult? = null,
    // The result a linear source hands to its output beside the verdict.
    val linearSourceResult: SourceExecutionResult? = null,
    val counters: List<Pair<String, String>> = emptyList(),
    // The local-search incumbent in source units, where the engine records it in its own.
    val incumbentObjective: Double? = null,
    val finite: FiniteRun? = null,
)

// What a finite run reports of itself. Its answer cannot tell an interrupted enumeration from an exhausted one, nor an
// unknown verdict from the incumbent beside it.
internal class FiniteRun(
    val verdict: Verdict,
    val solutions: Long,
    val elapsedMs: Long,
    val recordedReason: TerminationReason?,
)

internal fun exactSourceStatement(
    result: SourceExecutionResult,
    render: (OpenTheoryAssignment) -> String,
): ResultStatement = when (result) {
    is SourceExecutionResult.Linear -> when (val execution = result.result) {
        is OpenTheoryExecution.Satisfy ->
            satisfactionStatement(ResultKind.OPEN_SATISFACTION, result, emptyList(), render)

        is OpenTheoryExecution.Optimize -> result.linearOptimum?.let { linear ->
            linearStatement(
                linear, result.answer, render, execution.acceptedIncumbent, result.reason,
                result.completeSearchAdmitted, result.preparationStats,
            )
        } ?: optimizationStatement(ResultKind.OPEN_OPTIMIZATION, result, execution, emptyList(), render)
    }

    is SourceExecutionResult.TranscendentalOptimization -> optimizationStatement(
        ResultKind.TRANSCENDENTAL_OPTIMIZATION, result, result.result.result,
        transcendentalCounters(result.result.workSpent, result.result.representationDeclined), render,
    )

    is SourceExecutionResult.Quadratic -> quadraticStatement(result, render)

    is SourceExecutionResult.Polynomial -> satisfactionStatement(
        ResultKind.NATIVE_SATISFACTION, result,
        result.result.stats.workCounters() + result.result.stats.dyadicCounters() +
            resourceCounter("nraResource", result.result.resource?.name),
        render,
    )

    is SourceExecutionResult.Transcendental -> satisfactionStatement(
        ResultKind.NATIVE_SATISFACTION, result,
        transcendentalCounters(result.result.workSpent, result.result.representationDeclined), render,
    )

    is SourceExecutionResult.Refuted -> result.stated(ResultKind.REFUTED)

    is SourceExecutionResult.Declined -> result.stated(ResultKind.DECLINED)

    is SourceExecutionResult.Finite -> error("finite source execution requires its finite renderer")

    is SourceExecutionResult.Prepared -> error("preparation diagnostics require their diagnostic renderer")
}

// A limit or a ray can be proved from a base point that was never accepted as an incumbent, so the last point comes
// from the linear result and not from the answer.
internal fun linearStatement(
    linear: LinearOptimizationResult,
    answer: SourceAnswer,
    render: (OpenTheoryAssignment) -> String,
    receipt: SourceIncumbentPublication? = null,
    reason: TerminationReason? = null,
    completePool: Boolean? = null,
    preparation: PresolveStats? = null,
): ResultStatement = ResultStatement(
    ResultKind.LINEAR_OPTIMIZATION, answer, linear.stats, reason, completePool, preparation,
    optimizes = true,
    publishLastPoint = receipt?.publisher(render) ?: linear.incumbent?.let { incumbent ->
        publisher(linear.value?.let { SourceValue.Rational(it) }, OpenTheoryAssignment.Sampled(incumbent), render)
    },
    linearOptimum = linear,
)

internal fun linearSourceStatement(
    result: SourceExecutionResult,
    optimizes: Boolean,
    numerical: Boolean,
    publish: (LinearSourceWitness) -> Boolean,
): ResultStatement {
    val source = result.linearSource
        ?: return result.stated(ResultKind.UNBOUND_LINEAR_SOURCE, linearSourceResult = result)
    return result.stated(
        if (result is SourceExecutionResult.Finite) ResultKind.FINITE_LINEAR_SOURCE else ResultKind.LINEAR_SOURCE,
        optimizes = optimizes,
        publishLastPoint = source.incumbent?.let { incumbent ->
            { _: ArithmeticPublication -> publish(incumbent) }
        },
        linearSourceResult = result,
        counters = source.counters(numerical),
        incumbentObjective = source.incumbent?.objective?.toDouble() ?: Double.NaN,
    )
}

internal fun finiteStatement(
    result: SourceExecutionResult.Finite,
    outcome: FiniteSolveOutcome.Completed,
    stats: SolveStats,
    incumbentObjective: Double?,
): ResultStatement = ResultStatement(
    ResultKind.FINITE, result.answer, stats, result.reason, result.completeSearchAdmitted,
    incumbentObjective = incumbentObjective,
    finite = FiniteRun(
        outcome.verdict.toCliVerdict(), outcome.solutions, outcome.elapsedMs, outcome.terminationReason,
    ),
)

private fun satisfactionStatement(
    kind: ResultKind,
    result: SourceExecutionResult,
    counters: List<Pair<String, String>>,
    render: (OpenTheoryAssignment) -> String,
): ResultStatement = result.stated(
    kind,
    publishLastPoint = (result.answer as? SourceAnswer.Satisfied)?.let { satisfied ->
        { publication: ArithmeticPublication ->
            publication.publishWitness(render(satisfied.point))
            true
        }
    },
    counters = counters,
)

private fun optimizationStatement(
    kind: ResultKind,
    result: SourceExecutionResult,
    execution: OpenTheoryExecution.Optimize,
    counters: List<Pair<String, String>>,
    render: (OpenTheoryAssignment) -> String,
): ResultStatement = result.stated(
    kind,
    optimizes = true,
    publishLastPoint = execution.acceptedIncumbent?.publisher(render) ?: result.answer.publisher(render),
    counters = counters,
)

private fun quadraticStatement(
    result: SourceExecutionResult.Quadratic,
    render: (OpenTheoryAssignment) -> String,
): ResultStatement {
    val execution = result.result
    val receipt = execution.acceptedIncumbent
    val point = receipt?.incumbent ?: (execution.result as? QuadraticOptimizationResult.WithIncumbent)?.incumbent
    return result.stated(
        ResultKind.QUADRATIC_OPTIMIZATION,
        optimizes = true,
        publishLastPoint = point?.let {
            publisher(SourceValue.Algebraic(it.value), polynomialAssignment(it.sample), render, receipt?.version)
        },
        counters = execution.counters(),
    )
}

private fun SourceExecutionResult.stated(
    kind: ResultKind,
    optimizes: Boolean = false,
    publishLastPoint: ((ArithmeticPublication) -> Boolean)? = null,
    linearSourceResult: SourceExecutionResult? = null,
    counters: List<Pair<String, String>> = emptyList(),
    incumbentObjective: Double? = null,
): ResultStatement = ResultStatement(
    kind, answer, stats, reason, completeSearchAdmitted, preparationStats, optimizes, publishLastPoint,
    linearOptimum, (this as? SourceExecutionResult.Quadratic)?.result?.result, linearSourceResult, counters,
    incumbentObjective,
)

private val SourceExecutionResult.linearOptimum: LinearOptimizationResult?
    get() = ((this as? SourceExecutionResult.Linear)?.result as? OpenTheoryExecution.Optimize)?.result?.linearResult

private fun SourceIncumbentPublication.publisher(
    render: (OpenTheoryAssignment) -> String,
): (ArithmeticPublication) -> Boolean =
    publisher(value, OpenTheoryAssignment.Sampled(sample), render, version)

private fun SourceAnswer.publisher(
    render: (OpenTheoryAssignment) -> String,
): ((ArithmeticPublication) -> Boolean)? = when (this) {
    is SourceAnswer.Optimal -> publisher(value, point, render)
    is SourceAnswer.Limit -> publisher(value, point, render)
    is SourceAnswer.Unbounded -> publisher(value, point, render)
    is SourceAnswer.Incumbent -> publisher(value, point, render)
    is SourceAnswer.Satisfied -> publisher(null, point, render)
    is SourceAnswer.Scored, SourceAnswer.Prepared, SourceAnswer.Infeasible, is SourceAnswer.Undecided -> null
}

// An optimization point without a value stays unpublished.
private fun publisher(
    value: SourceValue?,
    point: OpenTheoryAssignment,
    render: (OpenTheoryAssignment) -> String,
    version: Long? = null,
): (ArithmeticPublication) -> Boolean = { publication ->
    value != null && publication.publish(value, version) { render(point) }
}

private fun transcendentalCounters(work: Long, representationDeclined: Boolean): List<Pair<String, String>> =
    listOf("transcendentalWork" to work.toString()) +
        resourceCounter("transcendentalResource", "RepresentationLimit".takeIf { representationDeclined })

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
            "nativeObjectiveBoundDirection" to if (bound.sense == ObjectiveSense.MINIMIZE) "lower" else "upper",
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
