package com.eignex.klause.solver.pipeline

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.TranscendentalAssignment
import com.eignex.klause.solver.open.algebraicRealValue
import com.eignex.klause.solver.open.withNearestReals
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.pipeline.integer.algebraicSample
import com.eignex.klause.solver.pipeline.linear.toSample
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.default
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.completion.DefaultContinuousLocalSupport
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.work.ArithmeticBudget
import com.eignex.util.numbers.parseBigInt

internal fun LocalSearchSolver.withContinuousSupport(): LocalSearchSolver =
    withContinuousSupport(DefaultContinuousLocalSupport(::TranscendentalArithmetic))

internal fun BacktrackSolver.Companion.source(problem: Problem): TestBacktrackSourceStrategy =
    TestBacktrackSourceStrategy(problem)

internal class TestBacktrackSourceStrategy(
    internal val source: Problem,
    private val projectionProviders: FactorProjectionProviders =
        (source as? BakedProblem)?.projectionProviders ?: FactorProjectionProviders.default(),
) {
    fun withProjectionProviders(providers: FactorProjectionProviders): TestBacktrackSourceStrategy =
        TestBacktrackSourceStrategy(source, providers)

    fun solve(
        engine: FiniteEngine,
        cancellation: ExecutionControl = ExecutionControl.Never,
    ): OpenTheoryResult = solve(
        PolynomialTheoryParams(cancellation = cancellation),
        TheoryParams(cancellation = cancellation),
        engine,
    )

    fun solve(params: BacktrackParams = BacktrackParams()): OpenTheoryResult = solve(
        PolynomialTheoryParams(
            cancellation = params.cancellation,
            strategy = PolynomialTheoryParams().strategy.copy(
                backtrack = params,
                assumptions = params.assumptions,
            ),
        ),
        TheoryParams(
            randomSeed = params.randomSeed ?: 0L,
            cancellation = params.cancellation,
            maxDecisions = minOf(params.maxDecisions, params.maxInstructions ?: Long.MAX_VALUE),
            nodeBudget = params.nodeBudget,
        ),
    )

    fun solve(
        polynomial: PolynomialTheoryParams,
        theory: TheoryParams = TheoryParams(),
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
    ): OpenTheoryResult {
        val backtrackStop = polynomial.strategy.backtrack.cancellation
        val combined = polynomial.cancellation or theory.cancellation or backtrackStop
        val owner = listOf(polynomial.cancellation, theory.cancellation, backtrackStop)
            .firstOrNull { it.accounting != null }
        val stop = if (combined.accounting != null || owner == null) combined else combined.withAccounting(owner)
        val preparation = ArithmeticBudget(stop, polynomial.maximumWork)
        val polyPrep = if (polynomial.maximumWork == null) stop else preparation
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.SATISFY,
                engine,
                providers = projectionProviders,
                cancellation = stop,
            ),
            polynomialCancellation = polyPrep,
        )
        invocation.declineReason?.let { return OpenTheoryResult.Unknown(it, SolveStats.EMPTY) }
        val backtrack = polynomial.strategy.backtrack.copy(cancellation = stop)
        val remainingWork = polynomial.maximumWork?.let { (it - preparation.spent).coerceAtLeast(0) }
        val execution = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { shape -> FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(backtrack)) },
                theory = theory.copy(cancellation = stop),
                polynomial = polynomial.copy(cancellation = stop, maximumWork = remainingWork),
            ),
        )
        val result = when (val answer = execution.answer) {
            is SourceAnswer.Satisfied -> OpenTheoryResult.Sat(answer.point, execution.stats)
            SourceAnswer.Infeasible -> OpenTheoryResult.Unsat(execution.stats)
            else -> OpenTheoryResult.Unknown(execution.reason ?: TerminationReason.Unsupported, execution.stats)
        }
        return result.withSourceSemantics(source.semantics)
    }

    fun optimizeOpen(
        objective: LinearObjective,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): OpenTheoryExecution {
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                ExecutionOperation.OPTIMIZE,
                FiniteEngine.BACKTRACK,
                objective,
                sense == ObjectiveSense.MAXIMIZE,
                providers = projectionProviders,
            ),
        )
        invocation.declineReason?.let { reason ->
            return OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(null, null, reason, SolveStats.EMPTY))
                .withSourceSemantics(source.semantics)
        }
        val execution = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { shape ->
                    FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(BacktrackParams()))
                },
            ),
        )
        val open = (execution.evidence as? NativeEvidence.Open)?.execution
            ?: OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(
                    null,
                    null,
                    execution.reason ?: TerminationReason.Unsupported,
                    execution.stats,
                ),
            )
        return open.withSourceSemantics(source.semantics)
    }

    fun optimize(
        objective: LinearObjective,
        params: BacktrackParams = BacktrackParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution = optimizeQuadratic(
        objective.toQuadraticObjectiveSpec(),
        sense,
        params,
    )

    fun optimize(
        objective: QuadraticObjectiveSpec,
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution = optimizeQuadratic(objective, sense, BacktrackParams(), engine)

    private fun optimizeQuadratic(
        objective: QuadraticObjectiveSpec,
        sense: ObjectiveSense,
        params: BacktrackParams,
        engine: FiniteEngine = FiniteEngine.BACKTRACK,
    ): QuadraticOptimizationExecution {
        val stop = params.cancellation
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                SourceAttachment(source),
                engine,
                objective,
                sense,
                projectionProviders,
                stop,
                stop,
                requiresQuadraticCompletion = true,
            ),
        )
        invocation.declineReason?.let { reason ->
            return QuadraticOptimizationExecution(
                QuadraticOptimizationResult.Unknown(null, reason, sense, SolveStats.EMPTY),
                PolynomialTheoryStats(),
                0L,
                0L,
                semantics = source.semantics,
            )
        }
        val execution = SourceSetup.execute(
            SourceExecutionRequest(
                invocation,
                finiteRequest = { shape -> FiniteSolveRequest(shape, SourceFiniteControls.Backtrack(params)) },
                theory = TheoryParams(
                    randomSeed = params.randomSeed ?: 0L,
                    cancellation = stop,
                    maxDecisions = minOf(params.maxDecisions, params.maxInstructions ?: Long.MAX_VALUE),
                    nodeBudget = params.nodeBudget,
                ),
                polynomial = PolynomialTheoryParams(
                    cancellation = stop,
                    strategy = PolynomialTheoryParams().strategy.copy(
                        backtrack = params,
                        assumptions = params.assumptions,
                    ),
                ),
            ),
        )
        val native = (execution.evidence as? NativeEvidence.Quadratic)?.execution
            ?: QuadraticOptimizationExecution(
                QuadraticOptimizationResult.Unknown(
                    null,
                    execution.reason ?: TerminationReason.Unsupported,
                    sense,
                    execution.stats,
                ),
                PolynomialTheoryStats(),
                0L,
                0L,
            )
        return native.withNearestReals().withSourceSemantics(source.semantics)
    }
}

internal fun TestBacktrackSourceStrategy.solveSample(params: BacktrackParams = BacktrackParams()): SolveResult =
    when (val result = solve(params)) {
        is OpenTheoryResult.Sat -> {
            val assignment = result.assignment
            val sample = when (assignment) {
                is OpenTheoryAssignment.Sampled -> assignment.sample
                is TranscendentalAssignment -> assignment.sample
                else -> {
                    val algebraic = List(source.numRealVars) { assignment.algebraicRealValue(it) }
                    if (algebraic.isNotEmpty() && algebraic.all { it != null }) {
                        algebraicSample(
                            BooleanArray(source.numBoolVars) { assignment.boolValue(it) },
                            List(source.numIntVars) { parseBigInt(assignment.intValue(it)) },
                            algebraic.filterNotNull(),
                        )
                    } else {
                        assignment.toSample(source)
                    }
                }
            }
            SolveResult.Sat(sample.withNearestReals(), result.stats, semantics = result.semantics)
        }
        is OpenTheoryResult.Unsat -> SolveResult.Unsat(stats = result.stats, semantics = result.semantics)
        is OpenTheoryResult.Unknown -> SolveResult.Unknown(result.reason, result.stats, semantics = result.semantics)
    }
