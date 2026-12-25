package com.eignex.klause.solver.execution

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveTuning
import com.eignex.klause.solver.open.NonlinearIntegerTheoryParams
import com.eignex.klause.solver.open.PolynomialStrategyParams
import com.eignex.klause.solver.open.PolynomialTheoryParams
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.TranscendentalTheoryParams
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptionReader
import com.eignex.klause.solver.source.ExecutionOptionScope
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.solver.source.presolve
import com.eignex.klause.solver.source.requestsFiniteNumericalCompanions
import com.eignex.klause.solver.source.requestsNumericalJointRepair
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.asWorkScheduled
import com.eignex.klause.util.includingStop

internal class SourceExecutionControls(
    val theory: TheoryParams,
    val polynomial: PolynomialTheoryParams,
    val nonlinearInteger: NonlinearIntegerTheoryParams?,
    val transcendental: TranscendentalTheoryParams?,
    val finiteRequest: (FiniteSolveShape) -> FiniteSolveRequest,
    val nodeBudget: NodeBudget?,
    val presolveConfig: PresolveConfig?,
    val prepareOnly: Boolean,
    val tuning: EngineTuning = EngineTuning.DEFAULT,
)

internal fun bindSourceExecutionControls(
    invocation: PreparedSourceInvocation,
    options: ExecutionOptions,
    finiteRequest: ((FiniteSolveShape) -> FiniteSolveRequest)?,
    randomSeed: Long?,
    nodeBudget: NodeBudget?,
    cores: Int,
    timeout: ExecutionControl,
    cancellation: ExecutionControl,
    presolveConfig: PresolveConfig?,
    presolveCancellation: ExecutionControl,
    presolveBudget: PresolveBudget?,
    policy: SourceExecutionPolicy,
): SourceExecutionControls {
    val reader = options.reader()
    val reproducible = reader[ExecutionOption.reproducible] == true
    if (reproducible && cores != 1) pipelineConfigError("reproducible mode requires one core")
    val limit = reader.defaulted(ExecutionOption.nodeLimit, nodeBudget?.limit)
    if (nodeBudget != null && limit != nodeBudget.limit) {
        pipelineConfigError("node-limit conflicts with the containing node allowance")
    }
    val budget = nodeBudget ?: limit?.let(::NodeBudget)
    val seed = reader[ExecutionOption.seed] ?: randomSeed ?: 0L
    val kind = invocation.executionKind
    val presolveTuning = options.tuning.presolve
    val basePresolve = (presolveConfig ?: PresolveConfig.DEFAULT).let { cfg ->
        if (presolveTuning != PresolveTuning.DEFAULT) cfg.withTuning(presolveTuning) else cfg
    }
    val preparation = reader.presolve(basePresolve)
    val prepareOnly = reader[ExecutionOption.dryRunPresolve] == true
    // A linear source qualifies native results in its own units; only its finite lowering has a preparation view.
    if (prepareOnly && invocation.source.formula is AttachedSourceFormula.Linear &&
        kind != SourceExecutionKind.FINITE
    ) {
        pipelineConfigError("dry-run-presolve requires finite execution of a linear source")
    }
    policy.validate(kind, invocation.request.engine, preparation.requested, prepareOnly, preparation.config,
        invocation.canonicalPolynomial)
    val explicitPresolve = preparation.config.takeIf { presolveConfig != null || preparation.requested }
    val resolvedPresolve = preparation.config.takeIf {
        presolveConfig != null || preparation.requested || presolveTuning != PresolveTuning.DEFAULT
    }
    val owner = if (cancellation.accounting != null) cancellation else invocation.cancellation
    val rawStop = invocation.cancellation.withAccounting(owner).includingStop(cancellation).includingStop(timeout)
    val stop = if (reproducible) rawStop.asWorkScheduled() else rawStop
    val effectivePresolveStop = if (reproducible) presolveCancellation.includingStop(stop).asWorkScheduled()
    else presolveCancellation.includingStop(stop)
    val selection = FiniteOptionSelection(invocation)
    val finiteOptions by lazy {
        selection.select(options).overriddenBy(ExecutionOptions(ExecutionOption.seed(seed)))
    }
    val finite: (FiniteSolveShape) -> FiniteSolveRequest = { shape ->
        val supplied = finiteRequest?.invoke(shape)
        if (supplied == null) {
            val engine = invocation.request.engine
            policy.validateCores(engine, cores)
            val enumerate = invocation.operation == ExecutionOperation.ENUMERATE
            FiniteSolveRequest(
                shape, engine, resolvedPresolve ?: PresolveConfig.DEFAULT, policy.explicitPresolve, enumerate,
                cancellation = stop, presolveCancellation = effectivePresolveStop, presolveBudget = presolveBudget,
                cores = cores, executionOptions = policy.options(engine, finiteOptions), randomSeed = seed,
                defaultArms = policy.arms(engine, cores), lpConfig = policy.lpConfig(engine),
                zeroObjectivePricing = policy.zeroObjectivePricing ?: LpZeroObjectivePricing.MIN_BOUND_SUPPORT,
                nodeBudget = budget, solveBudgetMillis = null, allSolutions = enumerate, solutionCap = null,
                deadlineExceeded = { timeout.isCancelled() }, onEvent = null, onPortfolioEvent = null,
                prepareOnly = prepareOnly,
            )
        } else {
            require(supplied.cores == cores) { "finite factory supplied a different lane count" }
            supplied.withSourceControls(finiteOptions, budget, seed, stop, policy, explicitPresolve, prepareOnly,
                selection, reproducible)
        }
    }
    if (kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED) {
        options.bound.validateKnown()
        val defaults = TheoryParams(nodeBudget = budget, randomSeed = seed, timeout = timeout,
            cancellation = stop)
        val theory = if (selection.hasCompanionLimits) defaults.copy(
            maxDecisions = reader[ExecutionOption.maxDecisions] ?: defaults.maxDecisions,
            maxFlips = reader[ExecutionOption.maxFlips] ?: defaults.maxFlips,
            maxInstructions = reader[ExecutionOption.maxInstructions],
        ).let {
            if (selection.acceptsCuts) it.withSourceCompanionControls(reader) else it.withSourceLpLimits(reader)
        } else defaults
        return SourceExecutionControls(
            theory,
            PolynomialTheoryParams(),
            null,
            null,
            finite,
            budget,
            explicitPresolve,
            prepareOnly,
            options.tuning,
        )
    }
    reader[ExecutionOption.portfolioProgress]
    val decisions = reader[ExecutionOption.maxDecisions] ?: BacktrackParams().maxDecisions
    val flips = reader[ExecutionOption.maxFlips] ?: LocalSearchParams().maxFlips
    val instructions = reader[ExecutionOption.maxInstructions]
    val iterations = reader[ExecutionOption.alnsIterations] ?: PolynomialStrategyParams().alnsIterations
    if (decisions < 0 || flips < 0 || instructions?.let { it < 0 } == true || iterations < 0) {
        pipelineConfigError("source strategy limits must be non-negative")
    }
    val strategy = PolynomialStrategyParams(
        backtrack = BacktrackParams(
            randomSeed = seed,
            maxDecisions = decisions,
            maxInstructions = instructions,
            nodeBudget = budget,
        ),
        localSearch = LocalSearchParams(
            randomSeed = seed,
            maxFlips = flips,
            maxInstructions = instructions,
            nodeBudget = budget,
        ),
        alnsIterations = iterations,
    )
    val linear = kind in setOf(SourceExecutionKind.LINEAR, SourceExecutionKind.HEURISTIC)
    val theory = if (linear) {
        val defaults = TheoryParams()
        TheoryParams(
            openWorkLimit = reader.defaulted(ExecutionOption.openWorkLimit, defaults.openWorkLimit) ?: Long.MAX_VALUE,
            maxDecisions = decisions,
            sharedRestart = reader[ExecutionOption.sharedRestart],
            maxLearnedClauses = reader[ExecutionOption.maxLearned],
            lbdGlue = reader[ExecutionOption.lbdGlue] ?: defaults.lbdGlue,
            openBranching = reader[ExecutionOption.openBranching] ?: defaults.openBranching,
            openLinearIncremental = reader[ExecutionOption.openLinearIncremental] ?: defaults.openLinearIncremental,
            timeout = timeout, cancellation = stop, nodeBudget = budget,
            alnsIterations = iterations, randomSeed = seed, maxFlips = flips, maxInstructions = instructions,
        ).withSourceCompanionControls(reader)
    } else {
        TheoryParams(nodeBudget = budget, randomSeed = seed, timeout = timeout, cancellation = stop)
    }
    val functionDefaults = TranscendentalTheoryParams()
    val polynomial = if (linear) {
        PolynomialTheoryParams(strategy = strategy)
    } else {
        val defaults = PolynomialTheoryParams()
        val denseDefault = if (kind == SourceExecutionKind.FUNCTIONS) {
            functionDefaults.maximumDenseCoefficients
        } else {
            defaults.maximumDenseCoefficients
        }
        val dense = reader.defaulted(ExecutionOption.nraDenseCoefficients, denseDefault?.toLong())
        if (dense != null && dense !in 1..Int.MAX_VALUE.toLong()) {
            pipelineConfigError("nra-dense-coefficients expects a positive Int or unlimited")
        }
        PolynomialTheoryParams(
            maximumWork = reader.defaulted(
                ExecutionOption.nraWorkLimit,
                if (kind == SourceExecutionKind.FUNCTIONS) functionDefaults.maximumWork else defaults.maximumWork,
            ),
            maximumDenseCoefficients = dense?.toInt(),
            maximumMatrixCells = reader.defaulted(
                ExecutionOption.nraMatrixCells,
                if (kind == SourceExecutionKind.FUNCTIONS) {
                    functionDefaults.maximumMatrixCells
                } else {
                    defaults.maximumMatrixCells
                },
            ),
            timeout = timeout,
            cancellation = stop,
            strategy = strategy,
        )
    }
    val integer = if (kind == SourceExecutionKind.NONLINEAR_INTEGER) {
        val defaults = NonlinearIntegerTheoryParams()
        NonlinearIntegerTheoryParams(
            polynomial,
            reader.defaulted(ExecutionOption.niaCandidates, defaults.maximumCandidates) ?: Long.MAX_VALUE,
            reader.defaulted(ExecutionOption.niaMoves, defaults.maximumMoves) ?: Long.MAX_VALUE,
            budget,
        )
    } else {
        null
    }
    val functions = if (kind == SourceExecutionKind.FUNCTIONS) {
        functionDefaults.copy(
            maximumWork = polynomial.maximumWork,
            maximumDenseCoefficients = polynomial.maximumDenseCoefficients,
            maximumMatrixCells = polynomial.maximumMatrixCells,
            timeout = timeout,
            cancellation = stop,
            strategy = strategy,
            nodeBudget = budget,
        )
    } else {
        null
    }
    reader.finish("source ${kind.name.lowercase()}", "common strategy controls and the selected family's native limits")
    return SourceExecutionControls(
        theory, polynomial, integer, functions, finite, budget, explicitPresolve, prepareOnly, options.tuning,
    )
}

private fun TheoryParams.withSourceLpLimits(reader: ExecutionOptionReader): TheoryParams = copy(
    sourceLpWorkLimit = reader.defaulted(ExecutionOption.sourceLpWorkLimit,
        sourceLpWorkLimit) ?: Long.MAX_VALUE,
    sourceLpAllocationLimit = reader.defaulted(ExecutionOption.sourceLpAllocationLimit,
        sourceLpAllocationLimit) ?: Long.MAX_VALUE,
    sourceLpOperations = reader[ExecutionOption.sourceLpOperations] ?: sourceLpOperations,
)

private fun TheoryParams.withSourceCompanionControls(reader: ExecutionOptionReader): TheoryParams =
    withSourceLpLimits(reader).copy(
        sourceCuts = reader[ExecutionOption.sourceCuts] ?: sourceCuts,
    )

private fun FiniteSolveRequest.withSourceControls(
    options: ExecutionOptions,
    budget: NodeBudget?,
    seed: Long,
    stop: ExecutionControl,
    policy: SourceExecutionPolicy,
    resolvedPresolve: PresolveConfig?,
    preparationOnly: Boolean,
    selection: FiniteOptionSelection,
    reproducible: Boolean,
): FiniteSolveRequest {
    require(sourceControls == null) { "native finite controls must use the typed source execution constructor" }
    require(nodeBudget == null || nodeBudget === budget) { "finite factory supplied a different node allowance" }
    require(executionOptions.bound.defaulted(ExecutionOption.nodeLimit, budget?.limit) == budget?.limit) {
        "finite factory supplied a conflicting node-limit"
    }
    val effectiveCancel = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else stop,
    ).includingStop(stop).let { if (reproducible) it.asWorkScheduled() else it }
    val effectivePresolve = presolveCancellation.withAccounting(
        if (presolveCancellation.accounting != null) presolveCancellation else stop,
    ).includingStop(stop).let { if (reproducible) it.asWorkScheduled() else it }
    val effectivePresolveConfig = (resolvedPresolve ?: presolveConfig).let { cfg ->
        if (options.tuning.presolve != PresolveTuning.DEFAULT) cfg.withTuning(options.tuning.presolve) else cfg
    }
    return FiniteSolveRequest(
        shape, engine, effectivePresolveConfig,
        explicitPresolveConfig || policy.explicitPresolve, solutionSetSensitive,
        cancellation = effectiveCancel, presolveCancellation = effectivePresolve,
        presolveBudget = presolveBudget, cores = cores,
        executionOptions = policy.options(engine, selection.select(executionOptions).overriddenBy(options)),
        randomSeed = seed, defaultArms = policy.arms(engine, cores, defaultArms),
        lpConfig = policy.lpConfig(engine, lpConfig),
        zeroObjectivePricing = policy.zeroObjectivePricing ?: zeroObjectivePricing,
        nodeBudget = budget, solveBudgetMillis = if (reproducible) null else solveBudgetMillis,
        allSolutions = allSolutions,
        solutionCap = solutionCap,
        deadlineExceeded = deadlineExceeded, onEvent = onEvent, onPortfolioEvent = onPortfolioEvent,
        onPortfolioFault = onPortfolioFault, prepareOnly = prepareOnly || preparationOnly,
        toleranceCheck = toleranceCheck,
    )
}

private class FiniteOptionSelection(invocation: PreparedSourceInvocation) {
    val acceptsCuts = invocation.requestsFiniteNumericalCompanions
    val hasCompanionLimits = acceptsCuts || invocation.requestsNumericalJointRepair

    private val consumed = buildSet {
        add(ExecutionOptionScope.PRESOLVE)
        add(ExecutionOptionScope.SOURCE_BOUNDARY)
        if (hasCompanionLimits) {
            add(ExecutionOptionScope.SOURCE_LP)
            add(ExecutionOptionScope.COMPANION_STRATEGY)
        }
        if (acceptsCuts) add(ExecutionOptionScope.SOURCE_CUTS)
    }

    fun select(options: ExecutionOptions): ExecutionOptions = options.without(consumed)
}
