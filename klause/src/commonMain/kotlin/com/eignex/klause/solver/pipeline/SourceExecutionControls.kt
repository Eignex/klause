package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.localsearch.LocalSearchParams
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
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
    val frontierProofLearning: SourceProofLearning,
    val frontierBranching: SourceReliabilityBranching = SourceReliabilityBranching.Automatic,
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
    val kind = SourceSetup.executionKind(invocation)
    val preparation = reader.presolve(presolveConfig ?: PresolveConfig.DEFAULT)
    val prepareOnly = reader[ExecutionOption.dryRunPresolve] == true
    // A linear source qualifies native results in its own units; only its finite lowering has a preparation view.
    if (prepareOnly && invocation.source.formula is AttachedSourceFormula.Linear &&
        kind != SourceExecutionKind.FINITE
    ) {
        pipelineConfigError("dry-run-presolve requires finite execution of a linear source")
    }
    policy.validate(kind, invocation.request.engine, preparation.requested, prepareOnly, preparation.config,
        invocation.canonicalPolynomial)
    val resolvedPresolve = preparation.config.takeIf { presolveConfig != null || preparation.requested }
    val owner = if ( cancellation.accounting != null) cancellation else invocation.cancellation
    val rawStop = invocation.cancellation.withAccounting(owner).includingStop(cancellation).includingStop(timeout)
    val stop = if (reproducible) rawStop.asWorkScheduled() else rawStop
    val effectivePresolveStop = if (reproducible) presolveCancellation.includingStop(stop).asWorkScheduled()
    else presolveCancellation.includingStop(stop)
    val companions = invocation.requestsFiniteNumericalCompanions
    val numericalRepair = invocation.requestsNumericalJointRepair
    val finiteOptions = options.withoutPresolve().without(
        "node-limit", "dry-run-presolve", "open-linear-incremental",
    ).withoutSourceCompanionControls(companions, numericalRepair)
        .overriddenBy(ExecutionOptions(ExecutionOption.seed(seed)))
    val finite: (FiniteSolveShape) -> FiniteSolveRequest = { shape ->
        val supplied = finiteRequest?.invoke(shape)
        if (supplied == null) {
            policy.finiteRequest(
                shape, invocation.request.engine, resolvedPresolve ?: PresolveConfig.DEFAULT,
                invocation.operation == ExecutionOperation.ENUMERATE,
                cancellation = stop, presolveCancellation = effectivePresolveStop,
                presolveBudget = presolveBudget, cores = cores, executionOptions = finiteOptions,
                randomSeed = seed, nodeBudget = budget,
                solveBudgetMillis = null, allSolutions = invocation.operation == ExecutionOperation.ENUMERATE,
                solutionCap = null, deadlineExceeded = { timeout.isCancelled() },
                onEvent = null, onPortfolioEvent = null, prepareOnly = prepareOnly,
            )
        } else {
            require(supplied.cores == cores) { "finite factory supplied a different lane count" }
            supplied.withSourceControls(finiteOptions, budget, seed, stop, policy, resolvedPresolve, prepareOnly,
                numericalCompanions = companions, numericalRepair = numericalRepair, reproducible = reproducible)
        }
    }
    if (kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED) {
        options.validateKnown()
        val defaults = TheoryParams(nodeBudget = budget, randomSeed = seed, timeout = timeout,
            cancellation = stop)
        val theory = if (companions || numericalRepair) defaults.copy(
            maxDecisions = reader[ExecutionOption.maxDecisions] ?: defaults.maxDecisions,
            maxFlips = reader[ExecutionOption.maxFlips] ?: defaults.maxFlips,
            maxInstructions = reader[ExecutionOption.maxInstructions],
        ).let {
            if (companions) it.withSourceCompanionControls(reader) else it.withSourceLpLimits(reader)
        } else defaults
        return SourceExecutionControls(
            theory,
            PolynomialTheoryParams(),
            null,
            null,
            finite,
            budget,
            resolvedPresolve,
            prepareOnly,
            if (companions) reader.frontierProofLearning() else SourceProofLearning.Automatic,
            if (companions) reader.frontierBranching() else SourceReliabilityBranching.Automatic,
        )
    }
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
            openHintFlips = reader[ExecutionOption.openHintFlips],
            openBranching = reader[ExecutionOption.openBranching] ?: defaults.openBranching,
            openLinearIncremental = reader[ExecutionOption.openLinearIncremental] ?: defaults.openLinearIncremental,
            openHintMinSplits = reader[ExecutionOption.openHintMinSplits] ?: defaults.openHintMinSplits,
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
            reader.defaulted(ExecutionOption.niaCellRefinement, defaults.cellRefinement),
            reader.defaulted(ExecutionOption.niaCellReuse, defaults.reuseSourceCells),
            reader.defaulted(ExecutionOption.niaCellSteering, defaults.steerSourceCells),
            reader.defaulted(ExecutionOption.niaIntegerRoots, defaults.admitIntegerRoots),
            reader.defaulted(ExecutionOption.niaResidues, defaults.residueRefutation),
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
        theory, polynomial, integer, functions, finite, budget, resolvedPresolve, prepareOnly,
        SourceProofLearning.Automatic,
    )
}

private fun ExecutionOptionReader.frontierProofLearning(): SourceProofLearning =
    when (val policy = this[ExecutionOption.sourceProofLearning]) {
        null, "automatic" -> SourceProofLearning.Automatic
        "disabled" -> SourceProofLearning.Disabled
        "withheld" -> SourceProofLearning.Withheld
        else -> pipelineConfigError("engine param source-proof-learning has unknown value " + policy)
    }

private fun ExecutionOptionReader.frontierBranching(): SourceReliabilityBranching =
    when (val policy = this[ExecutionOption.sourceReliabilityBranching]) {
        null, "automatic" -> SourceReliabilityBranching.Automatic
        "source-order" -> SourceReliabilityBranching.SourceOrder
        "withheld" -> SourceReliabilityBranching.Withheld
        else -> pipelineConfigError("engine param source-reliability-branching has unknown value " + policy)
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
        sourcePointCuts = reader[ExecutionOption.sourcePointCuts] ?: sourcePointCuts,
        sourceCutBranching = reader[ExecutionOption.sourceCutBranching] ?: sourceCutBranching,
        sourceAggregateCuts = reader[ExecutionOption.sourceAggregateCuts] ?: sourceAggregateCuts,
        sourceIncumbentCompletion = reader[ExecutionOption.sourceIncumbentCompletion]
            ?: sourceIncumbentCompletion,
        sourceRefutationCenterStep = reader[ExecutionOption.sourceRefutationCenterStep]
            ?: sourceRefutationCenterStep,
        sourceRefutationReuse = reader[ExecutionOption.sourceRefutationReuse] ?: sourceRefutationReuse,
        sourceRefutationPropagation = reader[ExecutionOption.sourceRefutationPropagation]
            ?: sourceRefutationPropagation,
    )

private fun FiniteSolveRequest.withSourceControls(
    options: ExecutionOptions,
    budget: NodeBudget?,
    seed: Long,
    stop: ExecutionControl,
    policy: SourceExecutionPolicy,
    resolvedPresolve: PresolveConfig?,
    preparationOnly: Boolean,
    numericalCompanions: Boolean,
    numericalRepair: Boolean,
    reproducible: Boolean = false,
): FiniteSolveRequest {
    require(sourceControls == null) { "native finite controls must use the typed source execution constructor" }
    require(nodeBudget == null || nodeBudget === budget) { "finite factory supplied a different node allowance" }
    require(executionOptions.reader().defaulted(ExecutionOption.nodeLimit, budget?.limit) == budget?.limit) {
        "finite factory supplied a conflicting node-limit"
    }
    val effectiveCancel = cancellation.withAccounting(
        if (cancellation.accounting != null) cancellation else stop,
    ).includingStop(stop).let { if (reproducible) it.asWorkScheduled() else it }
    val effectivePresolve = presolveCancellation.withAccounting(
        if (presolveCancellation.accounting != null) presolveCancellation else stop,
    ).includingStop(stop).let { if (reproducible) it.asWorkScheduled() else it }
    return FiniteSolveRequest(
        shape, engine, resolvedPresolve ?: presolveConfig,
        explicitPresolveConfig || policy.explicitPresolve, solutionSetSensitive,
        cancellation = effectiveCancel, presolveCancellation = effectivePresolve,
        presolveBudget = presolveBudget, cores = cores,
        executionOptions = policy.options(
            engine,
            executionOptions.withoutPresolve().without(
                "node-limit", "dry-run-presolve", "open-linear-incremental",
            ).withoutSourceCompanionControls(numericalCompanions, numericalRepair).overriddenBy(options),
        ),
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

private fun ExecutionOptions.withoutSourceCompanionControls(exact: Boolean, numerical: Boolean): ExecutionOptions {
    val limited = if (exact || numerical) {
        without("source-lp-work-limit", "source-lp-allocation-limit", "source-lp-operations")
    } else this
    return if (exact) limited.without(
        "source-cuts", "source-point-cuts", "source-cut-branching", "source-aggregate-cuts",
        "source-proof-learning", "source-reliability-branching",
        "source-refutation-reuse", "source-refutation-propagation",
        "source-incumbent-completion", "source-refutation-center-step",
    ) else limited
}
