package com.eignex.klause.cli.driver

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.defaultLp
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.cli.output.ArithmeticPublication
import com.eignex.klause.cli.output.ForwardingOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.VerdictContext
import com.eignex.klause.cli.stats.nodeBudgetStatPairs
import com.eignex.klause.cli.stats.presolveEffortStats
import com.eignex.klause.cli.usageError
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.pipeline.ExecutionOptions
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.FinitePipeline
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveShape
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionPolicy
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.solve
import com.eignex.klause.solver.result.PresolveStats
import com.eignex.klause.solver.result.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.process.processProperty
import kotlin.time.Duration

// Mode-agnostic solve driver: translates frontend flags, deadlines and source annotations into pipeline
// requests and renders their results through the mode's OutputProtocol.
internal object SolveCore {

    fun solve(rawSolvable: Solvable, context: RunContext, protocol: OutputProtocol) {
        val options = context.options
        val invocationStats = cliInvocationStats(context, rawSolvable.rendering)
        val output = object : ForwardingOutput(protocol) {
            override fun onStatistics(stats: SolveStats, solveTimeMs: Long, solutions: Long) {
                protocol.onAllowanceStatistics(context.debugStats?.pairs().orEmpty())
                protocol.onAllowanceStatistics(nodeBudgetStatPairs(context.nodeBudget))
                protocol.onAllowanceStatistics(invocationStats.pairs(stats))
                protocol.onStatistics(stats, solveTimeMs, solutions)
            }
        }
        val publication = ArithmeticPublication(output)
        val engine = context.resolvedEngine()
        // Presolve runs once, before any worker is built, so every worker shares the transformed problem.
        // The pipeline drops solution-set-altering passes for a pure-LS engine unless `--presolve` is explicit.
        val policy = executionPolicy(options, options.presolve != null)
        val config = options.presolve?.let { PresolveConfig.parse(it) } ?: context.config.presolveConfig()
        // Symmetry breaking collapses symmetric solutions, so it is unsound when a satisfaction run
        // enumerates (`-a`) or caps several solutions (`-n N`).
        val solutionSetSensitive = !rawSolvable.optimize && (options.allSolutions || (options.solutionCap ?: 1L) > 1L)
        val reproducible = context.reproducible
        val openCores = options.parallel ?: 1
        if (reproducible && openCores != 1) usageError("reproducible mode requires one core")
        // One invocation deadline covers presolve, LP preparation and search. It must stop the driver, not
        // only the engine, or the driver keeps re-entering arms that cancel at their first poll.
        val deadline = context.deadlineAtMs
        val deadlineCancel = context.invocationStop
        val (presolveCancel, presolveBudget) = presolveAllowance(context, deadlineCancel)
        val solverParams = context.params.solverParams
        val nodeBudget = context.nodeBudget
        val sourceControls = rawSolvable.sourceInvocation?.let { invocation ->
            SourceExecutionRequest(
                invocation, policy, ExecutionOptions.parse(solverParams),
                finiteRequest = { shape ->
                    finiteRequest(
                        shape, context, engine, openCores, config, solutionSetSensitive,
                        presolveCancel, presolveBudget, deadlineCancel, deadline, nodeBudget, policy,
                        rawSolvable.numericalCompletion, rawSolvable.toleranceCheck,
                    )
                },
                cores = openCores, randomSeed = options.randomSeed, nodeBudget = nodeBudget,
                timeout = deadlineCancel, presolveConfig = config,
                presolveCancellation = presolveCancel, presolveBudget = presolveBudget,
            )
        }
        when (val pipeline = rawSolvable.rendering) {
            is SourceRendering.LinearSource -> {
                solveLinearSource(rawSolvable, pipeline, requireNotNull(sourceControls), context, output, publication)
                return
            }

            is SourceRendering.ExactSource -> {
                solveCapturedSource(
                    rawSolvable, pipeline, context, output, publication, requireNotNull(sourceControls),
                ) { budgetSpent(context, it) }
                return
            }

            is SourceRendering.Interrupted -> {
                output.begin(optimize = false, maximize = false)
                output.onVerdictContext(VerdictContext(terminationReason = pipeline.reason))
                output.onComplete(Verdict.UNKNOWN)
                if (context.statistics) output.onStatistics(SolveStats.EMPTY, rawSolvable.routingElapsedMs, 0L)
                return
            }

            SourceRendering.FiniteCp -> {
                if (sourceControls != null) {
                    executeFinite(
                        requireNotNull(sourceControls.finiteRequest).invoke(rawSolvable.finiteShape),
                        rawSolvable, context, output,
                    )
                    return
                }
            }
        }
        val cancel = nodeBudget?.let { deadlineCancel or ExecutionControl { it.exhausted() } } ?: deadlineCancel
        // `-p N` is the core count. Portfolio engines run sequentially at `-p1` and as a parallel pool
        // otherwise; `fixed` is single-core.
        val cores = options.parallel ?: 1
        when (engine) {
            // A source search annotation decides the heuristic and selector params are rejected; an
            // unannotated model has no heuristic to preserve, so its run accepts them.
            FiniteEngine.FIXED -> {
                runBacktrack(
                    rawSolvable, context, output, config, solutionSetSensitive, presolveCancel, presolveBudget,
                    cancel, deadline, nodeBudget, policy,
                )
            }

            // A single resolved arm runs as a one-arm pool.
            FiniteEngine.BACKTRACK, FiniteEngine.LOCAL_SEARCH, FiniteEngine.MIXED, FiniteEngine.ALNS ->
                runPortfolio(
                    rawSolvable, context, output, cores, engine, config, solutionSetSensitive, presolveCancel,
                    presolveBudget, cancel, nodeBudget, policy,
                )
        }
    }

    // Some backends leave backendTimedOut false, so the shared deadline also identifies timeouts.
    private fun budgetSpent(context: RunContext, backendTimedOut: Boolean): Boolean =
        backendTimedOut || context.deadlineAtMs?.let { nowMillis() >= it } == true

    // The floor lets a short run still buy a pass worth entering; the ceiling keeps that floor from taking
    // the whole run.
    internal fun derivedPresolveBudgetMs(timeLimitMs: Long?, fraction: Double): Long {
        if (timeLimitMs == null) return CliKnobs.DEFAULT_PRESOLVE_BUDGET_MS
        val share = (timeLimitMs * fraction).toLong()
        val ceiling = (timeLimitMs * CliKnobs.MAX_PRESOLVE_BUDGET_SHARE).toLong()
        return minOf(share.coerceAtLeast(CliKnobs.MIN_PRESOLVE_BUDGET_MS), ceiling)
    }

    // The elapsed ceiling reserves time for search when work underprices preparation.
    internal fun presolveAllowance(
        context: RunContext,
        solveCancel: ExecutionControl,
    ): Pair<ExecutionControl, PresolveBudget?> {
        val budget = context.presolveBudget
        val phaseStop = context.presolveTimeCancellation or solveCancel
        return (budget?.orSpent(phaseStop) ?: phaseStop) to budget
    }

    private fun runBacktrack(
        solvable: Solvable,
        context: RunContext,
        output: OutputProtocol,
        presolveConfig: PresolveConfig,
        solutionSetSensitive: Boolean,
        presolveCancellation: ExecutionControl,
        presolveBudget: PresolveBudget?,
        cancel: ExecutionControl,
        deadline: Long?,
        nodeBudget: NodeBudget?,
        policy: SourceExecutionPolicy,
    ) {
        executeFinite(
            finiteRequest(
                solvable.finiteShape, context, FiniteEngine.FIXED, context.options.parallel ?: 1, presolveConfig,
                solutionSetSensitive, presolveCancellation, presolveBudget, cancel, deadline, nodeBudget,
                policy, solvable.numericalCompletion, solvable.toleranceCheck,
            ),
            solvable,
            context,
            output,
        )
    }

    private fun presolveWorkText(budget: PresolveBudget?, before: Long, elapsed: Duration): String = budget?.let {
        ", work ${it.spent() - before} in ${elapsed.inWholeMilliseconds}ms (${it.spent()} of ${it.allowance})"
    }.orEmpty()

    private fun runPortfolio(
        solvable: Solvable,
        context: RunContext,
        output: OutputProtocol,
        cores: Int,
        engine: FiniteEngine,
        presolveConfig: PresolveConfig,
        solutionSetSensitive: Boolean,
        presolveCancellation: ExecutionControl,
        presolveBudget: PresolveBudget?,
        cancel: ExecutionControl,
        nodeBudget: NodeBudget?,
        policy: SourceExecutionPolicy,
    ) {
        executeFinite(
            finiteRequest(
                solvable.finiteShape, context, engine, cores, presolveConfig,
                solutionSetSensitive, presolveCancellation, presolveBudget, cancel, null, nodeBudget,
                policy, solvable.numericalCompletion, solvable.toleranceCheck,
            ),
            solvable,
            context,
            output,
        )
    }

    private fun executionPolicy(options: CliOptions, explicitPresolve: Boolean): SourceExecutionPolicy {
        fun ceiling(value: String?): LpConfig? = value?.let {
            runCatching { LpConfig.parse(it) }.getOrElse { failure -> usageError("--lp: ${failure.message}") }
        }
        val arms = processProperty(CliKnobs.portfolioArms)?.let { value ->
            value.toIntOrNull()?.takeIf { it > 0 }
                ?: usageError("portfolio arm default expects a positive integer")
        }
        return SourceExecutionPolicy(
            ceiling(options.lp), ceiling(defaultLp()), arms,
            options.lpPricing.takeIf { options.lpPricingExplicit }, explicitPresolve,
        )
    }

    private fun finiteRequest(
        shape: FiniteSolveShape,
        context: RunContext,
        engine: FiniteEngine,
        cores: Int,
        presolveConfig: PresolveConfig,
        solutionSetSensitive: Boolean,
        presolveCancellation: ExecutionControl,
        presolveBudget: PresolveBudget?,
        cancel: ExecutionControl,
        deadline: Long?,
        nodeBudget: NodeBudget?,
        policy: SourceExecutionPolicy,
        numericalCompletion: Boolean = false,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ): FiniteSolveRequest {
        val options = context.options
        val fixed = engine == FiniteEngine.FIXED
        return policy.finiteRequest(
            shape = shape,
            engine = engine,
            presolveConfig = presolveConfig,
            solutionSetSensitive = solutionSetSensitive,
            presolveBudget = presolveBudget,
            cores = cores,
            executionOptions = ExecutionOptions.parse(context.params.solverParams).let {
                if (numericalCompletion) it.withNumericalCompletion() else it
            },
            randomSeed = options.randomSeed,
            cancellation = cancel,
            presolveCancellation = presolveCancellation,
            nodeBudget = nodeBudget,
            solveBudgetMillis = if (context.reproducible) null else options.timeLimitMs,
            allSolutions = options.allSolutions,
            solutionCap = options.solutionCap,
            deadlineExceeded = { fixed && deadline != null && nowMillis() > deadline },
            onEvent = if (fixed) verboseListener(options.verbose, context.diagnostic, context.commentPrefix) else null,
            onPortfolioEvent = if (fixed) {
                null
            } else {
                portfolioVerboseListener(options.verbose, context.diagnostic, context.commentPrefix)
            },
            onPortfolioFault = if (fixed) null else { fault -> warnPortfolioFault(fault, context.diagnostic) },
            toleranceCheck = toleranceCheck,
        )
    }

    private fun executeFinite(
        request: FiniteSolveRequest,
        solvable: Solvable,
        context: RunContext,
        output: OutputProtocol,
    ) {
        val workBefore = request.presolveBudget?.spent() ?: 0L
        val callbacks = FiniteSolveCallbacks(
            onSample = { sample -> emit(output, solvable, sample) },
            onImprovement = { improvement ->
                val (objective, continuousObjective) = emit(output, solvable, improvement.sample)
                if (context.statistics) {
                    output.onImprovement(
                        improvement.workerLabel,
                        objective ?: improvement.objective.toLong(),
                        continuousObjective,
                        improvement.elapsedMs,
                    )
                }
            },
        )
        val invocation = request.shape.sourceInvocation
        val result = if (invocation == null) {
            FinitePipeline.solve(request, callbacks)
        } else {
            (
                SourceSetup.execute(
                    SourceExecutionRequest(invocation, finiteRequest = { shape ->
                        require(shape === request.shape) { "finite CLI request belongs to another source invocation" }
                        request
                    }),
                    SourceExecutionCallbacks(finite = callbacks),
                ) as SourceExecutionResult.Finite
                ).result
        }
        val preparation = result.preparation
        cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
            val p0 = solvable.finiteProblem
            val p1 = preparation.problem
            "presolve [${request.engine.id}]: factors ${p0.numFactors}→${p1.numFactors}, " +
                "ints ${p0.numIntVars}→${p1.numIntVars}, bools ${p0.numBoolVars}→${p1.numBoolVars}" +
                presolveWorkText(request.presolveBudget, workBefore, result.preparationElapsed)
        }
        when (val outcome = result.outcome) {
            FiniteSolveOutcome.PreparedOnly -> {
                printPresolved(
                    solvable.finiteProblem,
                    preparation.problem,
                    preparation.presolve,
                    result.preparationElapsed,
                    context.loadElapsedMs,
                    preparation.constructionBakeElapsed,
                    context.diagnostic,
                )
                return
            }

            is FiniteSolveOutcome.DryRun -> {
                output.begin(solvable.optimize, solvable.maximize)
                context.diagnostic(outcome.heading)
                outcome.lines.forEach(context.diagnostic)
            }

            is FiniteSolveOutcome.Completed -> {
                output.begin(solvable.optimize, solvable.maximize)
                output.onVerdictContext(
                    VerdictContext(
                        budgetExhausted = budgetSpent(context, outcome.stats.run.timedOut),
                        terminationReason = outcome.terminationReason,
                        completePool = result.completeSearchAdmitted,
                    ),
                )
                output.onComplete(outcome.verdict.toCliVerdict())
                stats(
                    context,
                    output,
                    withModelObjective(
                        outcome.stats.copy(
                            presolve = (outcome.stats.presolve ?: PresolveStats()).copy(
                                effort = presolveEffortStats(
                                    request.presolveConfig,
                                    request.presolveBudget,
                                    result.preparationElapsed,
                                ),
                            ),
                        ),
                        solvable,
                        outcome.bestSample,
                    ),
                    outcome.elapsedMs + solvable.routingElapsedMs,
                    outcome.solutions,
                )
            }
        }
    }

    private fun FiniteSolveVerdict.toCliVerdict(): Verdict = when (this) {
        FiniteSolveVerdict.SAT -> Verdict.SATISFIABLE
        FiniteSolveVerdict.UNSAT -> Verdict.UNSATISFIABLE
        FiniteSolveVerdict.UNKNOWN -> Verdict.UNKNOWN
        FiniteSolveVerdict.OPTIMAL -> Verdict.OPTIMAL
        FiniteSolveVerdict.BEST_FOUND -> Verdict.BEST_FOUND
        FiniteSolveVerdict.UNBOUNDED -> Verdict.UNBOUNDED
    }

    // Returns the objective pair so callers such as arm attribution need not re-evaluate it.
    private fun emit(output: OutputProtocol, solvable: Solvable, sample: Sample): Pair<Long?, Double?> {
        solvable.exactObjectiveValue?.invoke(sample)?.let { exact ->
            output.onExactSolution(solvable.render(sample), exact)
            return if (exact.den == BIG_ONE && exact.num.fitsLong()) exact.num.toLongExact() to null
            else null to exact.toDouble()
        }
        val objective = solvable.objectiveValue?.invoke(sample)
        val continuousObjective = solvable.continuousObjectiveValue?.invoke(sample)
        output.onSolution(solvable.render(sample), objective, continuousObjective)
        return objective to continuousObjective
    }

    private fun stats(context: RunContext, output: OutputProtocol, s: SolveStats, ms: Long, solutions: Long) {
        if (context.statistics) output.onStatistics(s, ms, solutions)
    }

    // The engine records the LS incumbent in its minimizing frame; the sign-corrected objectiveValue
    // re-expresses it in the model's orientation.
    private fun withModelObjective(s: SolveStats, solvable: Solvable, sample: Sample?): SolveStats {
        val routed = s.copy(lp = s.lp.mergedWith(solvable.routingLpStats))
        if (sample == null || s.ls.incumbentObjective.isNaN()) return routed
        // The statistic is a Double, so it reports the continuous contribution where there is one
        // rather than the discrete part alone.
        solvable.exactObjectiveValue?.let { exact ->
            return routed.copy(ls = routed.ls.copy(incumbentObjective = exact(sample).toDouble()))
        }
        solvable.continuousObjectiveValue?.let { exact ->
            return routed.copy(ls = routed.ls.copy(incumbentObjective = exact(sample)))
        }
        val objectiveValue = solvable.objectiveValue ?: return routed
        return routed.copy(ls = routed.ls.copy(incumbentObjective = objectiveValue(sample).toDouble()))
    }
}
