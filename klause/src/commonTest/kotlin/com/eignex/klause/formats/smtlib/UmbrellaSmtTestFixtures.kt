package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.assertIs

internal fun admitSmt(
    text: String,
    unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
    unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): SmtLibProblem = when (
    val outcome = SmtLib.parse(text, unboundedIntLo, unboundedIntHi, semanticOverrides)
        .prepare(settings, cancellation, cancellation)
) {
    is DeferredSourceOutcome.Ready -> outcome.metadata as SmtLibProblem
    is DeferredSourceOutcome.Declined -> throw CancellationException(
        outcome.detail ?: "SMT source preparation declined: ${outcome.reason}",
    )
    is DeferredSourceOutcome.Refuted -> error("unexpected SMT refutation")
}

internal fun admitAssertions(
    vararg assertions: String,
    bools: String = "",
    ints: String = "",
    reals: String = "",
): SmtLibProblem {
    fun declare(names: String, sort: String) =
        names.split(' ').filter { it.isNotEmpty() }.map { "(declare-const $it $sort)" }
    val declarations = declare(bools, "Bool") + declare(ints, "Int") + declare(reals, "Real")
    return admitSmt((declarations + assertions.map { "(assert $it)" }).joinToString("\n"))
}

internal fun SmtLibProblem.solveSource(): OpenTheoryResult = model.solveSource()

internal fun Problem.solveSource(params: BacktrackParams = BacktrackParams(randomSeed = 0L)): OpenTheoryResult {
    val invocation = SourceSetup.prepare(
        SourceSetupRequest(SourceAttachment(this), ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK),
    )
    var sample: Sample? = null
    val result = SourceSetup.execute(
        SourceExecutionRequest(
            invocation,
            finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.Backtrack(params)) },
            theory = TheoryParams(assumptions = params.assumptions),
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    backtrack = params.copy(assumptions = Assumptions.None),
                    assumptions = params.assumptions,
                ),
            ),
        ),
        SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ sample = it }, { sample = it.sample })),
    )
    return result.toOpenTheoryResult(sample)
}

internal fun Problem.solveSource(params: LocalSearchParams): OpenTheoryResult {
    val invocation = SourceSetup.prepare(
        SourceSetupRequest(SourceAttachment(this), ExecutionOperation.SATISFY, FiniteEngine.LOCAL_SEARCH),
    )
    var sample: Sample? = null
    val result = SourceSetup.execute(
        SourceExecutionRequest(
            invocation,
            finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.LocalSearch(params)) },
            theory = TheoryParams(assumptions = params.assumptions),
            polynomial = PolynomialTheoryParams(
                strategy = PolynomialStrategyParams(
                    localSearch = params.copy(assumptions = Assumptions.None),
                    assumptions = params.assumptions,
                ),
            ),
        ),
        SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ sample = it }, { sample = it.sample })),
    )
    return result.toOpenTheoryResult(sample)
}

internal fun Problem.solveSourceSample(params: BacktrackParams = BacktrackParams(randomSeed = 0L)): SolveResult =
    when (val result = solveSource(params)) {
        is OpenTheoryResult.Sat -> {
            val sample = (result.assignment as? OpenTheoryAssignment.Sampled)?.sample
                ?: result.assignment.toSample(this)
            SolveResult.Sat(sample, result.stats)
        }
        is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats)
        is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats)
    }

private fun SourceExecutionResult.toOpenTheoryResult(finiteSample: Sample?): OpenTheoryResult =
    when (val evidence = evidence) {
        is NativeEvidence.Open -> assertIs<OpenTheoryExecution.Satisfy>(evidence.execution).result
        is NativeEvidence.Finite -> {
            val outcome = assertIs<FiniteSolveOutcome.Completed>(evidence.result.outcome)
            when (outcome.verdict) {
                FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                    OpenTheoryAssignment.Sampled(requireNotNull(outcome.bestSample ?: finiteSample)), outcome.stats,
                )
                FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(outcome.stats)
                else -> OpenTheoryResult.Unknown(
                    (evidence.result.evidence.nativeSourceResult as? SolveResult.Unknown)?.reason
                        ?: TerminationReason.RepresentationDeclined,
                    outcome.stats,
                )
            }
        }
        null -> if (answer is SourceAnswer.Infeasible) {
            OpenTheoryResult.Unsat(SolveStats.EMPTY)
        } else {
            OpenTheoryResult.Unknown(reason ?: TerminationReason.Unsupported, SolveStats.EMPTY)
        }
        else -> error("unexpected source result: $this")
    }
