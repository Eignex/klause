package com.eignex.klause.solver.pipeline

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.editing
import com.eignex.klause.portfolio.spending
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl

/** Inputs for resolving a finite portfolio route into an execution or diagnostic plan. */
class PortfolioPlanRequest(
    /** Finite route whose portfolio composition is being planned. */
    val engine: FiniteEngine,
    /** Whether the model carries a minimization objective. */
    val optimize: Boolean,
    /** Worker count selected by the frontend. */
    val cores: Int,
    /** Immutable engine tuning settings. */
    val executionOptions: ExecutionOptions,
    /** Optional seed supplied by the frontend. */
    val randomSeed: Long?,
    /** Default arm-pool size when the parameters do not override it. */
    val defaultArms: Int,
    /** Ceiling applied to LP-enabled backtrack arms. */
    val lpCeiling: LpConfig,
    /** Entering-column policy for exactly zero-objective LP solves. */
    val zeroObjectivePricing: LpZeroObjectivePricing,
    /** One invocation-wide backtrack node allowance, if selected. */
    val nodeBudget: NodeBudget?,
    /** Optional model search-annotation arm. */
    val annotationArm: BacktrackParams?,
    /** Source tolerance semantics for every arm's continuous completion; see [BacktrackParams.toleranceCheck]. */
    val toleranceCheck: ((Sample) -> Boolean)? = null,
) {
    /** Frontend parameter strings these options were parsed from; empty for directly typed options. */
    val engineParams: List<String> get() = executionOptions.originalPairs.toList()

    /** Build from repeatable frontend parameter strings. */
    constructor(
        engine: FiniteEngine,
        optimize: Boolean,
        cores: Int,
        engineParams: List<String>,
        randomSeed: Long?,
        defaultArms: Int,
        lpCeiling: LpConfig,
        zeroObjectivePricing: LpZeroObjectivePricing,
        nodeBudget: NodeBudget?,
        annotationArm: BacktrackParams?,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ) : this(
        engine = engine,
        optimize = optimize,
        cores = cores,
        executionOptions = ExecutionOptions.parse(engineParams),
        randomSeed = randomSeed,
        defaultArms = defaultArms,
        lpCeiling = lpCeiling,
        zeroObjectivePricing = zeroObjectivePricing,
        nodeBudget = nodeBudget,
        annotationArm = annotationArm,
        toleranceCheck = toleranceCheck,
    )
}

/** A resolved finite portfolio route, before a problem is materialized into workers. */
sealed class PortfolioPlan {
    /** Construct this scenario and execute it through the finite portfolio executor. */
    class Execute(
        /** Scenario to execute through the finite portfolio executor. */
        val scenario: PortfolioScenario,
    ) : PortfolioPlan() {
        internal var satDonorKeys: List<Pair<Int, Long>> = emptyList()
    }

    /** Render the resolved local-search recipes instead of executing them. */
    class LocalSearchDryRun(
        /** Resolved local-search recipes, or `null` for the curated catalog. */
        val pool: List<() -> LocalSearchRecipe>?,
    ) : PortfolioPlan()

    /** Render the resolved backtrack recipes instead of executing them. */
    class BacktrackDryRun(
        /** Resolved backtrack recipes, or `null` for the curated catalog. */
        val pool: List<() -> BacktrackRecipe>?,
        /** Problem kind used to resolve the backtrack recipes. */
        val kind: Kind,
        /** Zero-objective LP pricing rendered for every resolved arm. */
        val zeroObjectivePricing: LpZeroObjectivePricing,
    ) : PortfolioPlan()
}

/** Inputs for resolving the single fixed backtrack route into solver parameters. */
class FixedBacktrackPlanRequest(
    /** Optional search annotation compiled from the source model. */
    val annotatedParams: BacktrackParams?,
    /** Immutable engine tuning settings. */
    val executionOptions: ExecutionOptions,
    /** Optional seed supplied by the frontend. */
    val randomSeed: Long?,
    /** ExecutionControl shared by the solve route. */
    val cancellation: ExecutionControl,
    /** One invocation-wide backtrack node allowance, if selected. */
    val nodeBudget: NodeBudget?,
    /** Advisory wall-clock budget for LP subcomponents. */
    val solveBudgetMillis: Long?,
    /** LP configuration selected by the frontend. */
    val lpConfig: LpConfig,
    /** Entering-column policy for exactly zero-objective LP solves. */
    val zeroObjectivePricing: LpZeroObjectivePricing,
    /** Optional engine event sink supplied by the frontend. */
    val onEvent: ((SearchEvent) -> Unit)?,
) {
    /** Frontend parameter strings these options were parsed from; empty for directly typed options. */
    val engineParams: List<String> get() = executionOptions.originalPairs.toList()

    /** Build from repeatable frontend parameter strings. */
    constructor(
        annotatedParams: BacktrackParams?,
        engineParams: List<String>,
        randomSeed: Long?,
        cancellation: ExecutionControl,
        nodeBudget: NodeBudget?,
        solveBudgetMillis: Long?,
        lpConfig: LpConfig,
        zeroObjectivePricing: LpZeroObjectivePricing,
        onEvent: ((SearchEvent) -> Unit)?,
    ) : this(
        annotatedParams = annotatedParams,
        executionOptions = ExecutionOptions.parse(engineParams),
        randomSeed = randomSeed,
        cancellation = cancellation,
        nodeBudget = nodeBudget,
        solveBudgetMillis = solveBudgetMillis,
        lpConfig = lpConfig,
        zeroObjectivePricing = zeroObjectivePricing,
        onEvent = onEvent,
    )
}

/** Resolved parameters for the annotation-following finite backtrack route. */
class FixedBacktrackPlan(
    /** Parameters passed to the fixed backtrack solver. */
    val params: BacktrackParams,
    /** Whether the frontend should render parameters rather than execute them. */
    val dryRun: Boolean,
)

/** Resolve fixed-route policy without constructing a problem-specific solver or rendering frontend output. */
fun FinitePipeline.planFixedBacktrack(request: FixedBacktrackPlanRequest): FixedBacktrackPlan {
    val annotation = request.annotatedParams
    val base = annotation ?: BacktrackPresets.conflictDriven()
    val engineParams = request.executionOptions.reader()
    val dryRun = engineParams[ExecutionOption.dryRunSolver] ?: false
    val params = applyFixedBacktrackParams(
        base.copy(
            randomSeed = request.randomSeed ?: base.randomSeed,
            cancellation = request.cancellation,
            nodeBudget = request.nodeBudget,
            solveBudgetMillis = request.solveBudgetMillis,
            propagationCancelFloor = if (request.solveBudgetMillis != null) 0 else base.propagationCancelFloor,
            onEvent = request.onEvent,
            lpConfig = request.lpConfig,
            zeroObjectivePricing = request.zeroObjectivePricing,
        ),
        engineParams,
        allowSelectors = annotation == null,
    )
    // A model that states its own search owns the branch order, so the LP may bound it but never steer
    // it: LP-guided branching picks the variable before the configured selector is asked, which is the
    // one thing this route exists to prevent. The same rule [allowSelectors] applies to the selectors,
    // and applied after the overrides for the same reason — the annotation outranks a `--param`.
    val annotated = annotation != null
    return FixedBacktrackPlan(
        if (annotated) params.copy(lpPlan = params.lpPlan.copy(branching = false)) else params,
        dryRun,
    )
}

/** Resolve portfolio policy without constructing a problem-specific engine or rendering frontend output. */
fun FinitePipeline.planPortfolio(request: PortfolioPlanRequest): PortfolioPlan {
    val mix = portfolioMix(request.engine)
    val params = request.executionOptions.reader()
    val lsResolution = if (mix != EngineMix.BACKTRACK) resolveLocalSearchRecipes(params) else LsResolution(null, false)
    if (lsResolution.dryRunSolver) return PortfolioPlan.LocalSearchDryRun(lsResolution.pool)

    val kind = if (request.optimize) Kind.COP else Kind.CSP
    val bt = if (mix != EngineMix.LOCAL_SEARCH) resolveBtRecipes(params, kind) else BtResolution(null, null)
    if (mix == EngineMix.BACKTRACK && params[ExecutionOption.dryRunSolver] == true) {
        // The listing renders each arm as it would be built: the pinned or curated recipes, edited and budgeted.
        val rebuilt = bt.edit != null || request.nodeBudget != null
        val listed = bt.pool ?: if (rebuilt) BacktrackCatalog.factories(kind) else null
        val pool = listed?.map { factory -> { factory().editing(bt.edit).spending(request.nodeBudget) } }
        return PortfolioPlan.BacktrackDryRun(pool, kind, request.zeroObjectivePricing)
    }

    val satDonorKeys = params[ExecutionOption.satDonorKeys]?.split(',')?.map { value ->
        val origin = value.substringBefore(':').toIntOrNull()
        val key = value.substringAfter(':', "").toLongOrNull()
        if (origin == null || origin < 0 || key == null) {
            pipelineConfigError("diagnostic-sat-donor-keys requires origin:key pairs")
        }
        origin to key
    }.orEmpty()
    if (satDonorKeys.isNotEmpty() &&
        (request.cores != 1 || !request.optimize || satDonorKeys.size > 32 ||
            satDonorKeys.distinctBy { it.second }.size != satDonorKeys.size)
    ) pipelineConfigError("diagnostic-sat-donor-keys requires distinct keys and single-core optimization")

    return PortfolioPlan.Execute(
        buildPortfolioScenario(
            p = params,
            fallbackSeed = request.randomSeed,
            cores = request.cores,
            kind = kind,
            defaultEngine = mix,
            defaultArms = request.defaultArms,
            lpCeiling = request.lpCeiling,
            zeroObjectivePricing = request.zeroObjectivePricing,
            lsPool = lsResolution.pool,
            btPool = bt.pool,
            btEdit = bt.edit,
            nodeBudget = request.nodeBudget,
            annotationArm = request.annotationArm?.copy(
                nodeBudget = request.nodeBudget,
                zeroObjectivePricing = request.zeroObjectivePricing,
            ),
        ).copy(toleranceCheck = request.toleranceCheck),
    ).also { it.satDonorKeys = satDonorKeys }
}
