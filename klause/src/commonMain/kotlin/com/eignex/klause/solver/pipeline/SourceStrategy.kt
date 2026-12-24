package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.compile.CompiledSchema
import com.eignex.klause.evidence.SourceValue
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.FactorProjectionProviders
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.SourceAnswer
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceExecutionResult
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.execution.minimizedValue
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective
import com.eignex.klause.solver.objective.toQuadraticObjectiveSpec
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.PolynomialTheoryStats
import com.eignex.klause.solver.open.QuadraticOptimizationExecution
import com.eignex.klause.solver.open.SourceIncumbentPublication
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.withNearestReals
import com.eignex.klause.solver.open.withSourceSemantics
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.result.QuadraticOptimizationResult
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ArithmeticWorkSource
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkCreditPool
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.reserveWork

/**
 * Source-aware strategy selected by the `source` factories of [BacktrackSolver] and [LocalSearchSolver].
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
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), ExecutionOperation.SATISFY, engine,
            providers = projectionProviders, cancellation = stop,
        ))
        val execution = SourceSetup.execute(SourceExecutionRequest(
            invocation, executionOptions, cores = cores, timeout = timeout, cancellation = cancellation,
            nodeBudget = nodeBudget,
        ))
        return satisfaction(execution, stop, timeout).withSourceSemantics(source.semantics)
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
        return quadraticOptimization(execution, sense) { stopReason(stop, timeout) }
            .withSourceSemantics(source.semantics).withNearestReals()
    }

    /**
     * Minimize a caller's score of source samples with [engine] and common execution controls. Presolve keeps only the
     * reductions that leave every source solution reachable, and [objective] sees completed samples in original
     * coordinates, never a reduced one. It may be asked about a search state that breaks a constraint, but never with
     * an integer outside its declared domain.
     *
     * Only the finite route can search by a score: a source with open integers, nonlinear reals or another theory
     * component answers `Unknown` with [TerminationReason.Unsupported]. An incumbent found before a stop is kept. A
     * [LinearObjective] has its own overload, which reads its coefficients.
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
        return scoredMinimum(execution).withSourceSemantics(source.semantics)
    }

    // The score is the caller's own function, so it is no source value of the answer and the finite result keeps it.
    private fun scoredMinimum(execution: SourceExecutionResult): MinimizeResult {
        val stats = execution.stats
        val scored = when (val answer = execution.answer) {
            is SourceAnswer.Scored -> answer
            SourceAnswer.Infeasible -> return MinimizeResult.Infeasible(stats = stats)
            else -> return MinimizeResult.Unknown(execution.incompleteReason, stats)
        }
        val found = (scored.point as OpenTheoryAssignment.Sampled).sample
        // The search already stopped, so its token cannot cut the check of the point it kept.
        val sample = if (compiledSchema == null) found else {
            compiledSchema.sourceBinding.bindOriginalSample(found, ExecutionControl.Never)
                ?: return MinimizeResult.Unknown(TerminationReason.RepresentationDeclined, stats)
        }
        val finite = (execution as SourceExecutionResult.Finite).result
        val score = requireNotNull(finite.bestScore) { "a scored incumbent carries its score" }
        return if (scored.optimal) {
            val gapBound = (finite.outcome as? FiniteSolveOutcome.Completed)?.gapBound
            MinimizeResult.Optimal(sample, score, stats, gapBound = gapBound?.toDouble())
        } else {
            MinimizeResult.BestFound(sample, score, execution.incompleteReason, stats)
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
        fun undecided(reason: TerminationReason) = OpenTheoryResult.Unknown(reason, SolveStats.EMPTY)
        if (scope.stop()) return undecided(scope.stopReason())
        if (!scope.supportsSource()) return undecided(TerminationReason.Unsupported)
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
        if (scope.stop()) return undecided(scope.stopReason())
        val request = executionRequest(invocation, scope) { reason -> return undecided(reason) }
        return satisfaction(SourceSetup.execute(request), scope.stop, scope.timeout)
    }

    // A stop during the run outranks what the run established, and a compiled witness is checked in its schema's frame.
    private fun satisfaction(
        execution: SourceExecutionResult,
        stop: ExecutionControl,
        timeout: ExecutionControl,
    ): OpenTheoryResult {
        val stats = execution.stats
        fun interrupted() = OpenTheoryResult.Unknown(stopReason(stop, timeout), stats)
        if (stop()) return interrupted()
        return when (val answer = execution.answer) {
            is SourceAnswer.Satisfied -> {
                val binding = compiledSchema?.sourceBinding
                val sample = when (val point = answer.point) {
                    is OpenTheoryAssignment.Sampled -> point.sample
                    is OpenTheoryAssignment.Difference -> point.sample
                    else -> null
                }
                if (binding == null || sample == null) return OpenTheoryResult.Sat(answer.point, stats)
                val bound = binding.bindOriginalSample(sample, stop) ?: return interrupted()
                OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(bound), stats)
            }
            SourceAnswer.Infeasible -> OpenTheoryResult.Unsat(stats)
            else -> OpenTheoryResult.Unknown(execution.incompleteReason, stats)
        }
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
        if (scope.stop()) return undecidedQuadratic(sense, scope.stopReason())
        if (!scope.supportsPolynomial(engine)) return undecidedQuadratic(sense, TerminationReason.Unsupported)
        val invocation = SourceSetup.prepare(SourceSetupRequest(
            sourceAttachment(), engine, objective, sense, projectionProviders, scope.stop, scope.stop,
            requiresQuadraticCompletion = true,
        ), polynomialCancellation = scope.polynomialPreparation())
        val execution = SourceSetup.execute(SourceExecutionRequest(invocation,
            theory = scope.theory, polynomial = scope.polynomial))
        return quadraticOptimization(execution, sense, scope::stopReason)
    }

    // A quadratic result holds its engine's certificates and work, so it is returned whole with its sample bound.
    private fun quadraticOptimization(
        execution: SourceExecutionResult,
        sense: ObjectiveSense,
        stopped: () -> TerminationReason,
    ): QuadraticOptimizationExecution {
        if (execution !is SourceExecutionResult.Quadratic) return undecidedQuadratic(sense, execution.incompleteReason)
        return compiledSchema?.sourceBinding?.bindResult(execution, stopped) ?: execution.result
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
        if (scope.stop()) return incomplete(scope.stopReason())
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
        val request = executionRequest(invocation, scope) { reason -> return incomplete(reason) }
        return SourceSetup.execute(request).openOptimization()
    }

    // The controls the selected route reads, or `declined` with the reason this strategy does not run that route.
    private inline fun executionRequest(
        invocation: PreparedSourceInvocation,
        scope: SourceInvocation,
        declined: (TerminationReason) -> Nothing,
    ): SourceExecutionRequest {
        val optimizing = invocation.operation == ExecutionOperation.OPTIMIZE
        return when (val route = invocation.engineRoute) {
            is SourceProblemRoute.Finite -> {
                if (invocation.admission?.runnable != true) declined(TerminationReason.Unsupported)
                SourceExecutionRequest(invocation, finiteRequest = { shape -> scope.finiteRequest(shape, engine) })
            }

            is SourceProblemRoute.OpenTheory, is SourceProblemRoute.UnsupportedOpen -> {
                // The executor of an unsupported source would search one whose preparation ran out of budget.
                if (route is SourceProblemRoute.UnsupportedOpen &&
                    route.preparedPlan.decline == PreparedPlanDecline.RESOURCE
                ) declined(TerminationReason.BudgetExhausted)
                if (!scope.supportsOpen(engine)) declined(TerminationReason.Unsupported)
                SourceExecutionRequest(invocation, theory = scope.theory)
            }

            is SourceProblemRoute.Polynomial, is SourceProblemRoute.IntegerPolynomial -> {
                // A polynomial optimum needs the algebraic result of `optimize`.
                if (optimizing || !scope.supportsPolynomial(engine)) declined(TerminationReason.Unsupported)
                SourceExecutionRequest(invocation, polynomial = scope.polynomial)
            }

            is SourceProblemRoute.Declined -> declined(route.reason)

            is SourceProblemRoute.Functions -> if (optimizing) {
                SourceExecutionRequest(invocation, theory = scope.theory, polynomial = scope.polynomial)
            } else {
                if (!scope.supportsPolynomial(engine)) declined(TerminationReason.Unsupported)
                SourceExecutionRequest(invocation, polynomial = scope.polynomial)
            }

            SourceProblemRoute.Refuted -> SourceExecutionRequest(invocation)
        }
    }

    private fun sourceAttachment(): SourceAttachment = compiledSchema?.sourceBinding?.attachment()
        ?: SourceAttachment(source)

    private fun undecidedQuadratic(
        sense: ObjectiveSense,
        reason: TerminationReason,
    ): QuadraticOptimizationExecution = QuadraticOptimizationExecution(
        QuadraticOptimizationResult.Unknown(null, reason, sense, SolveStats.EMPTY),
        PolynomialTheoryStats(),
        0,
        0,
    )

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
        fun stopReason(): TerminationReason = stopReason(stop, timeout)
        fun finiteRequest(shape: FiniteSolveShape, engine: FiniteEngine): FiniteSolveRequest = FiniteSolveRequest(
            shape,
            when (engine) {
                FiniteEngine.BACKTRACK -> SourceFiniteControls.Backtrack(backtrack)
                FiniteEngine.LOCAL_SEARCH -> SourceFiniteControls.LocalSearch(localSearch)
                else -> error("unsupported source strategy $engine")
            },
            deadlineExceeded = { stopReason() == TerminationReason.Timeout },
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
    }
}

// A dry run, a source refuted before a certifying engine ran, and an unbounded point whose ray fails the source check
// end without a recorded reason.
private val SourceExecutionResult.incompleteReason: TerminationReason
    get() = reason ?: TerminationReason.Unsupported

private fun stopReason(stop: ExecutionControl, timeout: ExecutionControl): TerminationReason =
    if (timeout() || stop.deadline()?.hasPassedNow() == true) TerminationReason.Timeout
    else TerminationReason.Cancelled

// An engine that reports in this form adds a linear result and its publication, which the answer does not hold.
private val SourceExecutionResult.nativeOptimization: OpenTheoryExecution.Optimize?
    get() = when (this) {
        is SourceExecutionResult.Linear -> result as? OpenTheoryExecution.Optimize
        is SourceExecutionResult.TranscendentalOptimization -> result.result
        else -> null
    }

// Only a finite search leaves a point without a native optimization, so that point is a sample of rational value.
private fun SourceExecutionResult.openOptimization(): OpenTheoryExecution {
    nativeOptimization?.let { return it }
    fun minimized(value: SourceValue) = invocation.minimizedValue((value as SourceValue.Rational).value)
    fun published(optimum: OpenTheoryOptimum, point: OpenTheoryAssignment, value: SourceValue): OpenTheoryExecution {
        val sample = (point as OpenTheoryAssignment.Sampled).sample
        return OpenTheoryExecution.Optimize(
            optimum, OpenEvidence(publication = SourceIncumbentPublication(1L, sample, value)),
        )
    }
    return when (val found = answer) {
        is SourceAnswer.Optimal -> published(OpenTheoryOptimum.Optimal(
            found.point, minimized(found.value), stats, gapBound = found.gapBound?.let { minimized(it.value) },
        ), found.point, found.value)
        is SourceAnswer.Unbounded -> published(
            OpenTheoryOptimum.Unbounded(found.point, minimized(found.value), stats), found.point, found.value,
        )
        is SourceAnswer.Incumbent -> published(
            OpenTheoryOptimum.Bounded(found.point, minimized(found.value), incompleteReason, stats),
            found.point, found.value,
        )
        SourceAnswer.Infeasible -> OpenTheoryExecution.Optimize(OpenTheoryOptimum.Infeasible(stats))
        else -> OpenTheoryExecution.Optimize(OpenTheoryOptimum.Bounded(null, null, incompleteReason, stats))
    }
}
