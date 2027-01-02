package com.eignex.klause.cli.driver

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.defaultLp
import com.eignex.klause.cli.config.effectiveNodeBudget
import com.eignex.klause.cli.config.params
import com.eignex.klause.cli.config.presolveBudget
import com.eignex.klause.cli.config.resolvedEngine
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.stats.RunTimes
import com.eignex.klause.cli.stats.nodeBudgetStatPairs
import com.eignex.klause.cli.usageError
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.effortStats
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveImprovement
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionPolicy
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceFiniteOptions
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.stats.PresolveStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BIG_ONE
import com.eignex.util.numbers.fitsLong
import com.eignex.util.numbers.toLongExact
import com.eignex.util.process.processProperty
import kotlin.time.Duration

// Mode-agnostic solve driver: translates frontend flags, deadlines and source annotations into pipeline
// requests and renders their results through the mode's OutputProtocol.
@InternalKlauseApi
object SolveCore {

    fun solve(solvable: Solvable, context: RunContext, protocol: OutputProtocol) {
        val options = context.options
        val invocationStats = cliInvocationStats(context, solvable)
        val output = object : OutputProtocol by protocol {
            override fun onStatistics(stats: SolveStats, times: RunTimes, solutions: Long) {
                protocol.onAllowanceStatistics(context.debugStats?.pairs().orEmpty())
                protocol.onAllowanceStatistics(nodeBudgetStatPairs(context.effectiveNodeBudget))
                protocol.onAllowanceStatistics(invocationStats.pairs(stats))
                protocol.onStatistics(stats, times, solutions)
            }

            override fun unwrap(): OutputProtocol = protocol.unwrap()
        }
        val report = SourceReport(output, context.clock, context.statistics, solvable.routingLpStats,
            budgetSpent = context::budgetSpent)
        val engine = context.resolvedEngine()
        // Presolve runs once, before any worker is built, so every worker shares the transformed problem.
        // The pipeline drops solution-set-altering passes for a pure-LS engine unless `--presolve` is explicit.
        val policy = executionPolicy(context, options.presolve != null)
        val config = options.presolve?.let { PresolveConfig.parse(it) } ?: PresolveConfig.DEFAULT
        val reproducible = context.reproducible
        val cores = options.parallel ?: 1
        if (reproducible && cores != 1) usageError("reproducible mode requires one core")
        // One invocation deadline covers presolve, LP preparation and search. It must stop the driver, not
        // only the engine, or the driver keeps re-entering arms that cancel at their first poll.
        val deadlineCancel = context.invocationStop
        val (presolveCancel, presolveBudget) = presolveAllowance(context, deadlineCancel)
        val executionOptions = context.params.executionOptions
        val nodeBudget = context.effectiveNodeBudget
        val sourceControls = SourceExecutionRequest(
            solvable.invocation, policy, executionOptions,
            finiteOptions = finiteOptions(context, engine),
            cores = cores, randomSeed = options.randomSeed, nodeBudget = nodeBudget,
            timeout = deadlineCancel, presolveConfig = config,
            presolveCancellation = presolveCancel, presolveBudget = presolveBudget,
        )
        when (solvable) {
            is Solvable.LinearSource -> report.solveLinearSource(solvable, sourceControls, context)
            is Solvable.ExactSource -> report.solveCapturedSource(solvable, context, sourceControls)
            is Solvable.Finite -> report.executeFinite(solvable, context, engine, sourceControls)
        }
    }

    @InternalKlauseApi
    fun presolveAllowance(
        context: RunContext,
        solveCancel: ExecutionControl,
    ): Pair<ExecutionControl, PresolveBudget> {
        val budget = context.presolveBudget
        return budget.orSpent(solveCancel) to budget
    }

    private fun presolveWorkText(budget: PresolveBudget?, before: Long, elapsed: Duration): String = budget?.let {
        val ceiling = if (it.isBounded) " (${it.spent()} of ${it.allowance})" else ""
        ", work ${it.spent() - before} in ${elapsed.inWholeMilliseconds}ms$ceiling"
    }.orEmpty()

    private fun executionPolicy(context: RunContext, explicitPresolve: Boolean): SourceExecutionPolicy {
        fun ceiling(value: String?): LpConfig? = value?.let {
            runCatching { LpConfig.parse(it) }.getOrElse { failure -> usageError("--lp: ${failure.message}") }
        }
        val arms = processProperty(CliKnobs.portfolioArms)?.let { value ->
            value.toIntOrNull()?.takeIf { it > 0 }
                ?: usageError("portfolio arm default expects a positive integer")
        }
        return SourceExecutionPolicy(
            ceiling(context.options.lp), ceiling(defaultLp()), arms, explicitPresolve,
        )
    }

    private fun finiteOptions(context: RunContext, engine: FiniteEngine): SourceFiniteOptions {
        val options = context.options
        val fixed = engine == FiniteEngine.FIXED
        return SourceFiniteOptions(
            solutionCap = options.solutionCap,
            solveBudgetMillis = options.timeLimitMs,
            deadlineExceeded = { fixed && context.timeLimitPassed },
            onEvent = if (fixed) verboseListener(options.verbose, context.diagnostic, context.commentPrefix) else null,
            onPortfolioEvent = if (fixed) {
                null
            } else {
                portfolioVerboseListener(options.verbose, context.diagnostic, context.commentPrefix)
            },
            onPortfolioFault = if (fixed) null else { fault -> warnPortfolioFault(fault, context.diagnostic) },
        )
    }

    private fun SourceReport.executeFinite(
        solvable: Solvable.Finite,
        context: RunContext,
        engine: FiniteEngine,
        controls: SourceExecutionRequest,
    ) {
        val presolveBudget = controls.presolveBudget
        val presolveConfig = requireNotNull(controls.presolveConfig)
        val workBefore = presolveBudget?.spent() ?: 0L
        val callbacks = FiniteSolveCallbacks(
            onSample = { sample -> emit(output, solvable, sample) },
            onImprovement = { emit(output, solvable, it.sample, it.takeIf { context.statistics }) },
        )
        val execution = SourceSetup.execute(controls, SourceExecutionCallbacks(finite = callbacks))
        val result = (execution.evidence as NativeEvidence.Finite).result
        val preparation = result.preparation
        cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
            val p0 = solvable.finiteProblem
            val p1 = preparation.problem
            "presolve [${engine.id}]: factors ${p0.numFactors}→${p1.numFactors}, " +
                "ints ${p0.numIntVars}→${p1.numIntVars}, bools ${p0.numBoolVars}→${p1.numBoolVars}" +
                presolveWorkText(presolveBudget, workBefore, result.preparationElapsed)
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
                val stats = outcome.stats.copy(
                    presolve = (outcome.stats.presolve ?: PresolveStats()).copy(
                        effort = presolveConfig.effortStats(presolveBudget, result.preparationElapsed),
                    ),
                )
                finite(execution, outcome, stats, modelObjective(stats, solvable, outcome.bestSample))
            }
        }
    }

    // `attributed` is the improvement to report beside the sample, or null to report the sample alone.
    private fun emit(
        output: OutputProtocol,
        solvable: Solvable.Finite,
        sample: Sample,
        attributed: FiniteSolveImprovement? = null,
    ) {
        val exact = solvable.exactObjectiveValue?.invoke(sample)
        if (exact != null && (exact.den != BIG_ONE || !exact.num.fitsLong())) {
            output.onExactSolution(solvable.render(sample), exact)
            attributed?.let { output.onImprovement(it.workerLabel, exact, it.elapsedMs) }
            return
        }
        val objective = exact?.num?.toLongExact()
        val continuousObjective = if (exact != null) null else solvable.continuousObjectiveValue?.invoke(sample)
        output.onSolution(solvable.render(sample), objective, continuousObjective)
        attributed?.let {
            output.onImprovement(it.workerLabel, objective ?: it.objective.toLong(), continuousObjective, it.elapsedMs)
        }
    }

    // The engine records the LS incumbent in its minimizing frame; the sign-corrected score
    // re-expresses it in the model's orientation.
    private fun modelObjective(stats: SolveStats, solvable: Solvable.Finite, sample: Sample?): Double? {
        if (sample == null || stats.ls.incumbentObjective.isNaN()) return null
        // The statistic is a Double, so it reports the continuous contribution where there is one
        // rather than the discrete part alone.
        solvable.exactObjectiveValue?.let { exact -> return exact(sample).toDouble() }
        return solvable.continuousObjectiveValue?.invoke(sample)
    }
}
