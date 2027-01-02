package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.projection.FactorProjectionProviders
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
import com.eignex.klause.solver.execution.assertLinear
import com.eignex.klause.solver.execution.assertSatisfaction
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.solver.source.providers
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport
import com.eignex.klause.util.ExecutionControl
import kotlin.test.assertIs

internal fun LocalSearchSolver.withContinuousSupport(): LocalSearchSolver =
    withContinuousSupport(DefaultContinuousLocalSupport())

internal fun SourceExecutionResult.verdict() = assertIs<OpenTheoryExecution.Satisfy>(assertLinear(this)).result

internal fun Problem.solveSource(
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
    providers: FactorProjectionProviders? = null,
    cancellation: ExecutionControl = ExecutionControl.Never,
    presolveConfig: PresolveConfig? = null,
): OpenTheoryResult {
    val source = SourceAttachment(this)
    val stop = cancellation or params.cancellation
    val invocation = SourceSetup.prepare(
        SourceSetupRequest(
            source, ExecutionOperation.SATISFY, FiniteEngine.BACKTRACK,
            providers = providers ?: source.providers, cancellation = stop,
        ),
    )
    val assumptions = params.assumptions
    val backtrack = params.copy(assumptions = Assumptions.None, cancellation = stop)
    var sample: Sample? = null
    val result = SourceSetup.execute(
        SourceExecutionRequest(
            invocation,
            finiteRequest = { shape ->
                FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(params.copy(cancellation = stop)))
            },
            theory = TheoryParams(cancellation = stop, assumptions = assumptions),
            polynomial = PolynomialTheoryParams(
                cancellation = stop,
                strategy = PolynomialStrategyParams(backtrack = backtrack, assumptions = assumptions),
            ),
            presolveConfig = presolveConfig,
        ),
        SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ sample = it }, { sample = it.sample })),
    )
    return result.toOpenTheoryResult(sample)
}

internal fun Problem.solveSourceSample(
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
): SolveResult = when (val result = solveSource(params)) {
    is OpenTheoryResult.Sat -> {
        val sample = (result.assignment as? OpenTheoryAssignment.Sampled)?.sample ?: result.assignment.toSample(this)
        SolveResult.Sat(sample, result.stats)
    }
    is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats)
    is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats)
}

internal fun Problem.optimizeSource(
    objective: LinearObjective,
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
    providers: FactorProjectionProviders? = null,
): SourceExecutionResult {
    val source = SourceAttachment(this)
    val invocation = SourceSetup.prepare(
        SourceSetupRequest(
            source, ExecutionOperation.OPTIMIZE, FiniteEngine.BACKTRACK, objective,
            providers = providers ?: source.providers, cancellation = params.cancellation,
        ),
    )
    val assumptions = params.assumptions
    val backtrack = params.copy(assumptions = Assumptions.None)
    return SourceSetup.execute(
        SourceExecutionRequest(
            invocation,
            finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.Backtrack(params)) },
            theory = TheoryParams(cancellation = params.cancellation, assumptions = assumptions),
            polynomial = PolynomialTheoryParams(
                cancellation = params.cancellation,
                strategy = PolynomialStrategyParams(backtrack = backtrack, assumptions = assumptions),
            ),
        ),
    )
}

internal fun SourceExecutionResult.toOpenTheoryResult(finiteSample: Sample? = null): OpenTheoryResult =
    when (val evidence = evidence) {
        is NativeEvidence.Open -> assertSatisfaction(this)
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
