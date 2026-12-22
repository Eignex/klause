package com.eignex.klause.solver

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.compile.CompiledSchema
import com.eignex.klause.compile.bindResult
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.Assumptions
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.evidence.SourceValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveResult
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.NativeSourceExecution
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryOptimum
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.PolynomialTheoryParams
import com.eignex.klause.solver.pipeline.PolynomialTheoryStats
import com.eignex.klause.solver.pipeline.PreparedPlanDecline
import com.eignex.klause.solver.pipeline.PreparedSourceInvocation
import com.eignex.klause.solver.pipeline.QuadraticOptimizationExecution
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceFiniteControls
import com.eignex.klause.solver.pipeline.SourceIncumbentPublication
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.TheoryParams
import com.eignex.klause.solver.pipeline.admission
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.maximizeSourceObjective
import com.eignex.klause.solver.pipeline.withNearestReals
import com.eignex.klause.solver.pipeline.withSourceSemantics
import com.eignex.klause.solver.result.MinimizeResult
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.solver.result.TerminationReason
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCreditPool
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.reserveWork

/**
 * Source-aware strategy selected by [BacktrackSolver.source] or [LocalSearchSolver.source].
 * Each operation arranges shared preparation and exact completion over [source], with private invocation state.
 * Published coordinates retain the source namespaces, including exact continuous and wide integer values.
 * The source arrays and factor payloads are borrowed read-only for this strategy's lifetime.
 * Finite sessions, enumeration and resumable tuning remain on the finite solver facades.
 */
class SourceStrategy internal constructor(
    /** Original model, before strategy projections or source-safe bound preparation. */
    val source: Problem,
    /** Default traversal or heuristic execution, without changing source constraints. */
    val engine: FiniteEngine,
    /** Captured schema names and typed source locations, when constructed from a schema or compilation. */
    val compiledSchema: CompiledSchema? = null,
    /** Factor mechanisms selected afresh for each operation's canonical source preparation. */
    val projectionProviders: FactorProjectionProviders = (source as? BakedProblem)?.projectionProviders
        ?: FactorProjectionProviders.Default,
) {
    init {
        require(engine == FiniteEngine.BACKTRACK || engine == FiniteEngine.LOCAL_SEARCH)
        require(compiledSchema == null || compiledSchema.sourceBinding.originalProblem === source)
    }

    /** Use this provider bundle for subsequent invocations over the same immutable source. */
    fun withProjectionProviders(providers: FactorProjectionProviders): SourceStrategy =
        SourceStrategy(source, engine, compiledSchema, providers)

    /** Run an explicit engine with common options and the containing source allowances. */
    fun solve(
        engine: FiniteEngine,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        cores: Int = 1,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        nodeBudget: NodeBudget? = null,
    ): OpenTheoryResult {
        val stop = timeout.withAccounting(cancellation) or cancellation
        fun stopped(stats: SolveStats = SolveStats.EMPTY): OpenTheoryResult.Unknown = OpenTheoryResult.Unknown(
            if (timeout() || stop.deadline()?.hasPassedNow() == true)
                TerminationReason.Timeout
            else
                TerminationReason.Cancelled, stats,
        )
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), ExecutionOperation.SATISFY, engine,
            providers = projectionProviders, cancellation = stop,
        ))
        var finiteWitness: Sample? = null
        val execution = SourceSetup.execute(
            SourceExecutionRequest(
                invocation, executionOptions, cores = cores, timeout = timeout, cancellation = cancellation,
                nodeBudget = nodeBudget,
            ),
            SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ finiteWitness = it }, {})),
        )
        val result = when (execution) {
            is SourceExecutionResult.Polynomial -> execution.result.result
            is SourceExecutionResult.Transcendental -> execution.result.result
            is SourceExecutionResult.Linear ->
                (execution.result as OpenTheoryExecution.Satisfy).result
            is SourceExecutionResult.Finite -> {
                val outcome = execution.result.outcome as? FiniteSolveOutcome.Completed
                    ?: return OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY)
                        .withSourceSemantics(source.semantics)
                when (outcome.verdict) {
                    FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                        OpenTheoryAssignment.Sampled(requireNotNull(outcome.bestSample ?: finiteWitness)),
                        outcome.stats,
                    )
                    FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(outcome.stats)
                    else -> OpenTheoryResult.Unknown(
                        (execution.result.nativeSourceResult as? SolveResult.Unknown)?.reason
                            ?: if (stop())
                                stopped().reason
                            else
                                TerminationReason.BudgetExhausted,
                        outcome.stats,
                    )
                }
            }
            is SourceExecutionResult.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
            is SourceExecutionResult.Declined -> OpenTheoryResult.Unknown(execution.reason, SolveStats.EMPTY)
            is SourceExecutionResult.Prepared, is SourceExecutionResult.Quadratic,
            is SourceExecutionResult.TranscendentalOptimization ->
                OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY)
        }
        if (stop()) return stopped(result.stats).withSourceSemantics(source.semantics)
        val sample = when (val assignment = (result as? OpenTheoryResult.Sat)?.assignment) {
            is OpenTheoryAssignment.Sampled -> assignment.sample
            is OpenTheoryAssignment.Difference -> assignment.sample
            else -> null
        }
        val bound = if (sample != null && compiledSchema != null) {
            compiledSchema.sourceBinding.bindOriginalSample(sample, stop)
                ?: return stopped(result.stats).withSourceSemantics(source.semantics)
        } else
            null
        return (if (bound != null && result is OpenTheoryResult.Sat) {
            result.copy(assignment = OpenTheoryAssignment.Sampled(bound))
        } else
            result).withSourceSemantics(source.semantics)
    }

    /** Optimize an affine source objective with an explicit engine and common execution controls. */
    fun optimize(
        objective: LinearObjective,
        engine: FiniteEngine,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
        cores: Int = 1,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        nodeBudget: NodeBudget? = null,
    ): QuadraticOptimizationExecution {
        val original = compiledSchema?.sourceBinding?.originalObjective(objective) ?: run {
            require(objective.sourcePairing == null) {
                "compiled helper objective requires its compiled source strategy"
            }
            objective.toQuadraticObjectiveSpec()
        }
        return optimize(original, engine, executionOptions, sense, cores, timeout, cancellation, nodeBudget)
    }

    /**
     * Optimize an exact quadratic source objective with an explicit engine and common execution controls. The
     * finished polynomial witness carries the nearest binary64 values for its algebraic coordinates when bounded
     * narrowing of their isolating intervals settles them.
     */
    fun optimize(
        objective: QuadraticObjectiveSpec,
        engine: FiniteEngine,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
        cores: Int = 1,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        nodeBudget: NodeBudget? = null,
    ): QuadraticOptimizationExecution {
        val stop = timeout.withAccounting(cancellation) or cancellation
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), engine, objective, sense, projectionProviders, stop, stop,
            requiresQuadraticCompletion = true,
        ))
        val execution = SourceSetup.execute(SourceExecutionRequest(
            invocation, executionOptions, cores = cores, timeout = timeout, cancellation = cancellation,
            nodeBudget = nodeBudget,
        ))
        return when (execution) {
            is SourceExecutionResult.Quadratic -> compiledSchema?.sourceBinding?.bindResult(execution) {
                if (timeout() || stop.deadline()?.hasPassedNow() == true)
                    TerminationReason.Timeout
                else
                    TerminationReason.Cancelled
            } ?: execution.result
            is SourceExecutionResult.Declined -> unsupportedQuadratic(sense, execution.reason)
            else -> unsupportedQuadratic(sense)
        }.withSourceSemantics(source.semantics).withNearestReals()
    }

    /**
     * Minimize a caller's score of source samples with [engine] and common execution controls. Presolve keeps only the
     * reductions that leave every source solution reachable, and [objective] sees completed samples in original
     * coordinates, never a reduced one. It may be asked about a search state that breaks a constraint, but never with
     * an integer outside its declared domain.
     *
     * Only the finite route can search by a score: a source with open integers, nonlinear reals or another theory
     * component answers `Unknown` with [TerminationReason.Unsupported]. An incumbent found before a stop is kept. A
     * [LinearObjective] has its own overload, which reads its coefficients. An
     * [com.eignex.klause.solver.objective.ExactObjective] decides by its exact scores when the source's semantics are
     * exact.
     */
    fun optimize(
        objective: Objective,
        engine: FiniteEngine = this.engine,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        cores: Int = 1,
        timeout: ExecutionControl = ExecutionControl.Never,
        cancellation: ExecutionControl = ExecutionControl.Never,
        nodeBudget: NodeBudget? = null,
    ): MinimizeResult {
        val stop = timeout.withAccounting(cancellation) or cancellation
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), engine, objective, projectionProviders, stop, stop,
            scoreFrame = compiledSchema?.sourceBinding?.originalProblem,
        ))
        val execution = SourceSetup.execute(SourceExecutionRequest(
            invocation, executionOptions, cores = cores, timeout = timeout, cancellation = cancellation,
            nodeBudget = nodeBudget,
        ))
        return when (execution) {
            is SourceExecutionResult.Finite -> scoredMinimum(execution.result)
            is SourceExecutionResult.Refuted -> MinimizeResult.Infeasible()
            is SourceExecutionResult.Declined -> MinimizeResult.Unknown(execution.reason)
            else -> MinimizeResult.Unknown(TerminationReason.Unsupported)
        }.withSourceSemantics(source.semantics)
    }

    private fun scoredMinimum(result: FiniteSolveResult): MinimizeResult {
        val outcome = result.outcome as? FiniteSolveOutcome.Completed
            ?: return MinimizeResult.Unknown(TerminationReason.Unsupported)
        val stats = outcome.stats
        if (outcome.verdict == FiniteSolveVerdict.UNSAT) return MinimizeResult.Infeasible(stats = stats)
        val reason = outcome.terminationReason ?: TerminationReason.BudgetExhausted
        val found = outcome.bestSample ?: return MinimizeResult.Unknown(reason, stats)
        // The search already stopped, so its token cannot cut the check of the point it kept.
        val sample = if (compiledSchema == null) found else {
            compiledSchema.sourceBinding.bindOriginalSample(found, ExecutionControl.Never)
                ?: return MinimizeResult.Unknown(TerminationReason.RepresentationDeclined, stats)
        }
        val score = requireNotNull(result.bestScore) { "a scored incumbent carries its score" }
        return if (outcome.verdict == FiniteSolveVerdict.OPTIMAL) {
            MinimizeResult.Optimal(sample, score.value, stats, gapBound = outcome.gapBound?.toDouble(),
                exactObjective = score.exact)
        } else {
            MinimizeResult.BestFound(sample, score.value, reason, stats, exactObjective = score.exact)
        }
    }

    /**
     * Solve through the shared source route. [polynomial] retains finite strategy controls and arithmetic limits;
     * [theory] supplies open-linear controls. Extra CP components, open-source assumption pins and finite seeding
     * hooks explicitly decline. Deduction scopes and tolerance acceptance also decline; exact polynomial LS
     * declines finite seeding and event hooks. A heuristic rejection never refutes the source.
     */
    fun solve(
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        theory: TheoryParams = TheoryParams(),
    ): OpenTheoryResult = solveSource(polynomial, theory).withSourceSemantics(source.semantics)

    private fun solveSource(polynomial: PolynomialTheoryParams, theory: TheoryParams): OpenTheoryResult {
        val scope = scope(polynomial, theory)
        if (scope.stop()) return scope.unknown()
        if (!scope.supportsSource()) return scope.unsupported()
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                sourceAttachment(),
                ExecutionOperation.SATISFY,
                engine,
                providers = projectionProviders,
                cancellation = scope.stop,
                boundCancellation = scope.stop,
            ),
            polynomialCancellation = scope.polynomialPreparation(),
        )
        val route = invocation.engineRoute
        if (scope.stop()) return scope.unknown()
        val result = when (route) {
            is SourceProblemRoute.NativeFormula -> {
                if (!scope.supportsPolynomial(engine)) return scope.unsupported()
                when (val execution = SourceSetup.execute(
                    SourceExecutionRequest(invocation, polynomial = scope.polynomial),
                )) {
                    is SourceExecutionResult.Polynomial -> execution.result.result
                    is SourceExecutionResult.Transcendental -> execution.result.result
                    is SourceExecutionResult.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
                    is SourceExecutionResult.Declined -> OpenTheoryResult.Unknown(execution.reason, SolveStats.EMPTY)
                    else -> error("native factor satisfaction requires a satisfaction result")
                }
            }

            is SourceProblemRoute.PolynomialTheory -> {
                if (!scope.supportsPolynomial(engine)) return scope.unsupported()
                when (val execution = SourceSetup.execute(
                    SourceExecutionRequest(invocation, polynomial = scope.polynomial),
                )) {
                    is SourceExecutionResult.Polynomial -> execution.result.result
                    is SourceExecutionResult.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
                    is SourceExecutionResult.Declined -> OpenTheoryResult.Unknown(execution.reason, SolveStats.EMPTY)
                    else -> error("polynomial satisfaction requires a satisfaction result")
                }
            }

            is SourceProblemRoute.Finite -> finiteSolve(invocation, scope)

            is SourceProblemRoute.OpenTheory -> {
                if (!scope.supportsOpen(engine)) {
                    return scope.unsupported()
                }
                satisfyOpen(invocation, scope)
            }

            is SourceProblemRoute.UnsupportedOpen -> {
                if (route.preparedPlan.decline == PreparedPlanDecline.RESOURCE) {
                    return OpenTheoryResult.Unknown(TerminationReason.BudgetExhausted, SolveStats.EMPTY)
                }
                if (!scope.supportsOpen(engine)) {
                    return scope.unsupported()
                }
                satisfyOpen(invocation, scope)
            }

            SourceProblemRoute.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
        }
        if (scope.stop()) return scope.unknown(result.stats)
        val binding = compiledSchema?.sourceBinding ?: return result
        if (result is OpenTheoryResult.Sat) {
            val sample = when (val assignment = result.assignment) {
                is OpenTheoryAssignment.Sampled -> assignment.sample
                is OpenTheoryAssignment.Difference -> assignment.sample
                else -> null
            }
            if (sample != null) {
                val bound = binding.bindOriginalSample(sample, scope.stop) ?: return scope.unknown(result.stats)
                return result.copy(assignment = OpenTheoryAssignment.Sampled(bound))
            }
        }
        return result
    }

    /** Solve with complete finite controls, retaining [polynomial]'s arithmetic limits and common assumptions. */
    fun solve(
        params: BacktrackParams,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        theory: TheoryParams = TheoryParams(),
    ): OpenTheoryResult {
        require(engine == FiniteEngine.BACKTRACK) { "BacktrackParams require a backtracking source strategy" }
        return solve(polynomial.copy(strategy = polynomial.strategy.copy(backtrack = params)), theory)
    }

    /** Solve with finite heuristic controls, retaining [polynomial]'s arithmetic limits and common assumptions. */
    fun solve(
        params: LocalSearchParams,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        theory: TheoryParams = TheoryParams(),
    ): OpenTheoryResult {
        require(engine == FiniteEngine.LOCAL_SEARCH) { "LocalSearchParams require a local-search source strategy" }
        return solve(polynomial.copy(strategy = polynomial.strategy.copy(localSearch = params)), theory)
    }

    /**
     * Optimize an affine objective over supported integer declarations and exact continuous constraints.
     * The lossless shared bridge retains exact values, objective direction, bounds and attainment results.
     * The incumbent's score uses an algebraic scalar. [optimizeOpen] can report symbolic scores from function sources.
     * Polynomial witnesses narrow their algebraic coordinates toward their nearest binary64 values.
     */
    fun optimize(
        objective: LinearObjective,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution = optimizeSource(objective, polynomial, sense)
        .withSourceSemantics(source.semantics).withNearestReals()

    private fun optimizeSource(
        objective: LinearObjective,
        polynomial: PolynomialTheoryParams,
        sense: ObjectiveSense,
    ): QuadraticOptimizationExecution {
        compiledSchema?.let { return optimizeSource(it.sourceBinding.originalObjective(objective), polynomial, sense) }
        require(objective.sourcePairing == null) { "compiled helper objective requires its compiled source strategy" }
        return optimizeSource(objective.toQuadraticObjectiveSpec(), polynomial, sense)
    }

    /** Optimize with complete finite controls and the shared exact affine-objective bridge. */
    fun optimize(
        objective: LinearObjective,
        params: BacktrackParams,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution {
        require(engine == FiniteEngine.BACKTRACK) { "BacktrackParams require a backtracking source strategy" }
        return optimize(objective, polynomial.copy(strategy = polynomial.strategy.copy(backtrack = params)), sense)
    }

    /** Optimize with finite heuristic controls and the shared exact affine-objective bridge. */
    fun optimize(
        objective: LinearObjective,
        params: LocalSearchParams,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution {
        require(engine == FiniteEngine.LOCAL_SEARCH) { "LocalSearchParams require a local-search source strategy" }
        return optimize(objective, polynomial.copy(strategy = polynomial.strategy.copy(localSearch = params)), sense)
    }

    /**
     * Optimize a captured exact quadratic objective over the source's integer and real constraints.
     * Polynomial witnesses narrow their algebraic coordinates toward their nearest binary64 values.
     */
    fun optimize(
        objective: QuadraticObjectiveSpec,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): QuadraticOptimizationExecution = optimizeSource(objective, polynomial, sense)
        .withSourceSemantics(source.semantics).withNearestReals()

    private fun optimizeSource(
        objective: QuadraticObjectiveSpec,
        polynomial: PolynomialTheoryParams,
        sense: ObjectiveSense,
    ): QuadraticOptimizationExecution {
        val scope = scope(polynomial, TheoryParams())
        if (scope.stop()) return unsupportedQuadratic(sense, scope.unknown().reason)
        if (!scope.supportsPolynomial(engine)) return unsupportedQuadratic(sense)
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), engine, objective, sense, projectionProviders, scope.stop, scope.stop,
            requiresQuadraticCompletion = true,
        ), polynomialCancellation = scope.polynomialPreparation())
        return when (val execution = SourceSetup.execute(SourceExecutionRequest(invocation,
            theory = scope.theory, polynomial = scope.polynomial))) {
            is SourceExecutionResult.Quadratic -> compiledSchema?.sourceBinding?.bindResult(execution) {
                scope.unknown().reason
            } ?: execution.result
            is SourceExecutionResult.Declined -> unsupportedQuadratic(sense, execution.reason)
            else -> unsupportedQuadratic(sense)
        }
    }

    /**
     * Optimize an affine source through its captured finite, linear or exact function execution.
     * Rational costs and bounds use minimization sense. Nonrational function values keep the source direction.
     * [sense] selects the source objective direction. [polynomial] controls exact function execution and [theory]
     * controls open linear execution.
     */
    fun optimizeOpen(
        objective: LinearObjective,
        polynomial: PolynomialTheoryParams = PolynomialTheoryParams(),
        theory: TheoryParams = TheoryParams(),
        sense: ObjectiveSense = ObjectiveSense.MINIMIZE,
    ): OpenTheoryExecution = optimizeOpenSource(objective, polynomial, theory, sense)
        .withSourceSemantics(source.semantics)

    private fun optimizeOpenSource(
        objective: LinearObjective,
        polynomial: PolynomialTheoryParams,
        theory: TheoryParams,
        sense: ObjectiveSense,
    ): OpenTheoryExecution {
        require(compiledSchema != null || objective.sourcePairing == null) {
            "compiled helper objective requires its compiled source strategy"
        }
        val sourceObjective = compiledSchema?.sourceBinding?.openObjective(objective)
            ?: if (compiledSchema == null)
                objective else
                return OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(null, null, TerminationReason.Unsupported, SolveStats.EMPTY),
                )
        val scope = scope(polynomial, theory)
        fun incomplete(reason: TerminationReason): OpenTheoryExecution = OpenTheoryExecution.Optimize(
            OpenTheoryOptimum.Bounded(null, null, reason, SolveStats.EMPTY),
        )
        if (scope.stop()) return incomplete(scope.unknown().reason)
        if (!scope.supportsSource()) return incomplete(TerminationReason.Unsupported)
        val invocation = SourceSetup.prepare(
            SourceSetupRequest(
                sourceAttachment(),
                ExecutionOperation.OPTIMIZE,
                engine,
                sourceObjective,
                maximize = sense == ObjectiveSense.MAXIMIZE,
                providers = projectionProviders,
                cancellation = scope.stop,
                boundCancellation = scope.stop,
            ),
            polynomialCancellation = scope.polynomialPreparation(),
        )
        val route = invocation.engineRoute
        if (route is SourceProblemRoute.UnsupportedOpen &&
            route.preparedPlan.decline == PreparedPlanDecline.RESOURCE
        ) {
            return incomplete(TerminationReason.BudgetExhausted)
        }
        return when (route) {
            is SourceProblemRoute.Finite -> {
                if (invocation.enginePlan?.capabilities?.admission(engine, invocation.operation)?.runnable != true) {
                    return incomplete(TerminationReason.Unsupported)
                }
                finiteOptimize(invocation, scope, sourceObjective)
            }

            is SourceProblemRoute.OpenTheory, is SourceProblemRoute.UnsupportedOpen -> {
                if (!scope.supportsOpen(engine)) return incomplete(TerminationReason.Unsupported)
                when (val execution = SourceSetup.execute(SourceExecutionRequest(invocation, theory = scope.theory))) {
                    is SourceExecutionResult.Linear -> execution.result
                    is SourceExecutionResult.Declined -> incomplete(execution.reason)
                    else -> error("open optimization requires a linear result")
                }
            }

            is SourceProblemRoute.NativeFormula -> {
                if (route.execution != null && route.execution !is NativeSourceExecution.Functions) {
                    return incomplete(TerminationReason.Unsupported)
                }
                val execution = SourceSetup.execute(SourceExecutionRequest(invocation,
                    theory = scope.theory, polynomial = scope.polynomial))
                when (execution) {
                    is SourceExecutionResult.TranscendentalOptimization -> execution.result.result
                    is SourceExecutionResult.Declined -> incomplete(execution.reason)
                    else -> error("exact function optimization requires a function result")
                }
            }

            SourceProblemRoute.Refuted -> {
                OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(SolveStats.EMPTY))
            }

            else -> incomplete(TerminationReason.Unsupported)
        }
    }

    private fun satisfyOpen(invocation: PreparedSourceInvocation, scope: SourceInvocation): OpenTheoryResult =
        when (val execution = SourceSetup.execute(SourceExecutionRequest(invocation, theory = scope.theory))) {
            is SourceExecutionResult.Linear -> (execution.result as OpenTheoryExecution.Satisfy).result
            is SourceExecutionResult.Declined -> OpenTheoryResult.Unknown(execution.reason, SolveStats.EMPTY)
            else -> error("open satisfaction requires a linear result")
        }

    private fun sourceAttachment(): SourceAttachment = compiledSchema?.sourceBinding?.attachment()
        ?: SourceAttachment(source)

    private fun unsupportedQuadratic(
        sense: ObjectiveSense,
        reason: TerminationReason = TerminationReason.Unsupported,
    ): QuadraticOptimizationExecution = QuadraticOptimizationExecution(
        QuadraticOptimizationResult.Unknown(null, reason, sense, SolveStats.EMPTY),
        PolynomialTheoryStats(),
        0,
        0,
    )

    private fun finiteSolve(invocation: PreparedSourceInvocation, scope: SourceInvocation): OpenTheoryResult {
        if (invocation.enginePlan?.capabilities?.admission(engine, invocation.operation)?.runnable != true) {
            return scope.unsupported()
        }
        val result = executeFinite(invocation, scope)
        val outcome = result.outcome as FiniteSolveOutcome.Completed
        return when (outcome.verdict) {
            FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                OpenTheoryAssignment.Sampled(requireNotNull(outcome.bestSample)), outcome.stats,
            )
            FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(outcome.stats)
            FiniteSolveVerdict.UNKNOWN -> OpenTheoryResult.Unknown(
                (result.nativeSourceResult as? SolveResult.Unknown)?.reason
                    ?: if (scope.stop())
                        scope.unknown().reason
                    else
                        TerminationReason.BudgetExhausted,
                outcome.stats,
            )
            else -> error("source satisfaction returned an optimization verdict")
        }
    }

    private fun executeFinite(invocation: PreparedSourceInvocation, scope: SourceInvocation): FiniteSolveResult {
        val execution = SourceSetup.execute(SourceExecutionRequest(invocation, finiteRequest = { shape ->
            val controls = when (engine) {
                FiniteEngine.BACKTRACK -> SourceFiniteControls.Backtrack(scope.backtrack)
                FiniteEngine.LOCAL_SEARCH -> SourceFiniteControls.LocalSearch(scope.localSearch)
                else -> error("unsupported source strategy $engine")
            }
            FiniteSolveRequest(shape, controls)
        }))
        return (execution as SourceExecutionResult.Finite).result
    }

    private fun finiteOptimize(
        invocation: PreparedSourceInvocation,
        scope: SourceInvocation,
        objective: LinearObjective,
    ): OpenTheoryExecution {
        val result = executeFinite(invocation, scope)
        val outcome = result.outcome as FiniteSolveOutcome.Completed
        val point = outcome.bestSample?.let { OpenTheoryAssignment.Sampled(it) }
        val sourceValue = outcome.bestSample?.let(objective::evaluateExact)
        val value = sourceValue?.let {
            if (invocation.maximizeSourceObjective) it.negated() else it
        }
        val reason = when (val native = result.nativeSourceMinimum) {
            is MinimizeResult.Unknown -> native.reason
            is MinimizeResult.BestFound -> native.reason
            is MinimizeResult.Unbounded -> TerminationReason.Unsupported
            else -> if (scope.stop())
                scope.unknown().reason
            else
                TerminationReason.BudgetExhausted
        }
        val optimum = when (outcome.verdict) {
            FiniteSolveVerdict.OPTIMAL -> OpenTheoryOptimum.Optimal(
                requireNotNull(point), requireNotNull(value), outcome.stats,
            )
            FiniteSolveVerdict.UNBOUNDED -> OpenTheoryOptimum.Unbounded(
                requireNotNull(point), requireNotNull(value), outcome.stats,
            )
            FiniteSolveVerdict.UNSAT -> OpenTheoryOptimum.Infeasible(outcome.stats)
            FiniteSolveVerdict.BEST_FOUND, FiniteSolveVerdict.UNKNOWN -> OpenTheoryOptimum.Bounded(
                point, value, reason,
                outcome.stats,
            )
            FiniteSolveVerdict.SAT -> error("source optimization returned a satisfaction verdict")
        }
        return OpenTheoryExecution.Optimize(optimum).also { execution ->
            outcome.bestSample?.let { sample ->
                execution.retainPublication(SourceIncumbentPublication(
                    1L, sample, SourceValue.Rational(requireNotNull(sourceValue)),
                ))
            }
        }
    }

    private fun scope(polynomial: PolynomialTheoryParams, theory: TheoryParams): SourceInvocation {
        val selected = if (engine == FiniteEngine.BACKTRACK) {
            polynomial.strategy.backtrack.assumptions
        } else {
            polynomial.strategy.localSearch.assumptions
        }
        val assumptions = polynomial.strategy.assumptions.mergedWith(selected)
        val selectedStop = if (engine == FiniteEngine.BACKTRACK) {
            polynomial.strategy.backtrack.cancellation
        } else {
            polynomial.strategy.localSearch.cancellation
        }
        val combined = polynomial.timeout.withAccounting(polynomial.cancellation) or polynomial.cancellation or
            theory.timeout.withAccounting(theory.cancellation) or theory.cancellation or selectedStop
        val owner = listOf(polynomial.cancellation, theory.cancellation, selectedStop)
            .firstOrNull { it.accounting != null }
        val stop = if (combined.accounting != null || owner == null) combined else combined.withAccounting(owner)
        val selectedBudget = if (engine == FiniteEngine.BACKTRACK) {
            polynomial.strategy.backtrack.nodeBudget
        } else {
            polynomial.strategy.localSearch.nodeBudget
        }
        require(theory.nodeBudget == null || selectedBudget == null || theory.nodeBudget === selectedBudget) {
            "source execution requires one shared node allowance"
        }
        val budget = selectedBudget ?: theory.nodeBudget
        val backtrack = polynomial.strategy.backtrack.copy(
            assumptions = assumptions, cancellation = stop, nodeBudget = budget,
        )
        val localSearch = polynomial.strategy.localSearch.copy(
            assumptions = assumptions, cancellation = stop, nodeBudget = budget,
        )
        val open = when (engine) {
            FiniteEngine.BACKTRACK -> theory.copy(
                cancellation = stop,
                maxDecisions = minOf(
                    theory.maxDecisions,
                    backtrack.maxDecisions,
                    backtrack.maxInstructions ?: Long.MAX_VALUE,
                ),
                nodeBudget = budget,
                randomSeed = backtrack.randomSeed ?: theory.randomSeed,
            )

            FiniteEngine.LOCAL_SEARCH -> theory.copy(
                cancellation = stop,
                maxFlips = minOf(theory.maxFlips, localSearch.maxFlips),
                maxInstructions = minOf(
                    theory.maxInstructions ?: Long.MAX_VALUE,
                    localSearch.maxInstructions ?: Long.MAX_VALUE,
                ).takeIf { it != Long.MAX_VALUE },
                nodeBudget = budget,
                randomSeed = localSearch.randomSeed ?: theory.randomSeed,
            )

            else -> error("unsupported source strategy $engine")
        }
        return SourceInvocation(
            assumptions,
            stop,
            polynomial.timeout or theory.timeout,
            backtrack,
            localSearch,
            open,
            polynomial.copy(
                cancellation = stop,
                strategy = polynomial.strategy.copy(
                    backtrack = backtrack,
                    localSearch = localSearch,
                    assumptions = assumptions,
                )
            ),
        )
    }

    private class SourceInvocation(
        val assumptions: Assumptions,
        val stop: ExecutionControl,
        val timeout: ExecutionControl,
        val backtrack: BacktrackParams,
        val localSearch: LocalSearchParams,
        val theory: TheoryParams,
        private val originalPolynomial: PolynomialTheoryParams,
    ) {
        private val preparationPool = WorkCreditPool(originalPolynomial.maximumWork)
        private val preparationPools = listOf(preparationPool)
        private val preparationWork: Long get() = preparationPool.spent
        val polynomial: PolynomialTheoryParams get() = originalPolynomial.copy(
            maximumWork = originalPolynomial.maximumWork?.let { (it - preparationWork).coerceAtLeast(0) },
        )
        fun polynomialPreparation(): ExecutionControl {
            if (originalPolynomial.maximumWork == null) return stop
            return object : ExecutionControl() {
                override fun isCancelled(): Boolean = stop() ||
                    preparationPool.exhausted
                override fun deadline() = stop.deadline()
                override val accounting: WorkMeter = WorkMeter { units ->
                    preparationPool.debit(units)
                    stop.charge (units)
                }
                override val admission: ArithmeticWorkSource get() {
                    val parent = stop.admission
                    val sink =
                        stop.accounting
                    return object : ArithmeticWorkSource {
                        override val quotaOwner get() = parent?.quotaOwner
                        override val quotaRemaining get() = parent?.quotaRemaining
                        override val quotaAvailable get() = parent?.quotaAvailable
                        override val exhausted get() = preparationPool.exhausted || parent?.exhausted == true
                        override fun reserve(maximum: Int) = reserveWork(maximum, preparationPools, parent) {
                            if (parent?.metered != true) sink?.charge(it.toLong())
                        }
                    }
                }
            }
        }
        fun unknown(stats: SolveStats = SolveStats.EMPTY): OpenTheoryResult.Unknown = OpenTheoryResult.Unknown(
            if (timeout() || stop.deadline()?.hasPassedNow() == true) {
                TerminationReason.Timeout
            } else {
                TerminationReason.Cancelled
            },
            stats,
        )
        fun supportsSource(): Boolean = assumptions.deductions.isEmpty &&
            backtrack.toleranceCheck == null && backtrack.componentFactory == null
        fun supportsPolynomial(engine: FiniteEngine): Boolean = supportsSource() &&
            (engine != FiniteEngine.LOCAL_SEARCH || supportsLocalHooks())
        private fun supportsLocalHooks(): Boolean = localSearch.initialAssignment == null &&
            localSearch.pooledIncumbents == null && localSearch.lsObjective == null && localSearch.onEvent == null
        fun supportsOpen(engine: FiniteEngine): Boolean = supportsSource() && assumptions.isEmpty && when (engine) {
            FiniteEngine.BACKTRACK -> backtrack.onEvent == null
            FiniteEngine.LOCAL_SEARCH -> supportsLocalHooks()
            else -> false
        }
        fun unsupported(): OpenTheoryResult.Unknown =
            OpenTheoryResult.Unknown(TerminationReason.Unsupported, SolveStats.EMPTY)
    }
}
