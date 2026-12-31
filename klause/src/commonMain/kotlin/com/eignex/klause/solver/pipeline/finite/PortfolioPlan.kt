package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.editing
import com.eignex.klause.portfolio.spending
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.BtResolution
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.LsResolution
import com.eignex.klause.solver.source.applyFixedBacktrackParams
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.solver.source.resolveBtRecipes
import com.eignex.klause.solver.source.resolveLocalSearchRecipes
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.asWorkScheduled

/** Inputs for resolving a finite portfolio route into an execution or diagnostic plan. */
internal class PortfolioPlanRequest(
    val engine: FiniteEngine,
    /** Whether the model carries a minimization objective. */
    val optimize: Boolean,
    val cores: Int,
    val executionOptions: ExecutionOptions,
    val randomSeed: Long?,
    /** Default arm-pool size when the parameters do not override it. */
    val defaultArms: Int,
    /** Ceiling applied to LP-enabled backtrack arms. */
    val lpCeiling: LpConfig,
    /** One invocation-wide backtrack node allowance, if selected. */
    val nodeBudget: NodeBudget?,
    val annotationArm: BacktrackParams?,
    /** Source tolerance semantics for every arm's continuous completion; see [BacktrackParams.toleranceCheck]. */
    val toleranceCheck: ((Sample) -> Boolean)? = null,
) {
    constructor(
        engine: FiniteEngine,
        optimize: Boolean,
        cores: Int,
        engineParams: List<String>,
        randomSeed: Long?,
        defaultArms: Int,
        lpCeiling: LpConfig,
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
        nodeBudget = nodeBudget,
        annotationArm = annotationArm,
        toleranceCheck = toleranceCheck,
    )
}

/** A resolved finite portfolio route, before a problem is materialized into workers. */
internal sealed class PortfolioPlan {
    /** Construct this scenario and execute it through the finite portfolio executor. */
    class Execute(
        val scenario: PortfolioScenario,
    ) : PortfolioPlan()

    /** Render the resolved local-search recipes instead of executing them. */
    class LocalSearchDryRun(
        /** Resolved local-search recipes, or `null` for the curated catalog. */
        val pool: List<() -> LocalSearchRecipe>?,
    ) : PortfolioPlan()

    /** Render the resolved backtrack recipes instead of executing them. */
    class BacktrackDryRun(
        /** Resolved backtrack recipes, or `null` for the curated catalog. */
        val pool: List<() -> BacktrackRecipe>?,
        val kind: Kind,
    ) : PortfolioPlan()
}

/** Inputs for resolving the single fixed backtrack route into solver parameters. */
internal class FixedBacktrackPlanRequest(
    val annotatedParams: BacktrackParams?,
    val executionOptions: ExecutionOptions,
    val randomSeed: Long?,
    val cancellation: ExecutionControl,
    /** One invocation-wide backtrack node allowance, if selected. */
    val nodeBudget: NodeBudget?,
    /** Advisory wall-clock budget for LP subcomponents. */
    val solveBudgetMillis: Long?,
    val lpConfig: LpConfig,
    val onEvent: ((SearchEvent) -> Unit)?,
) {
    constructor(
        annotatedParams: BacktrackParams?,
        engineParams: List<String>,
        randomSeed: Long?,
        cancellation: ExecutionControl,
        nodeBudget: NodeBudget?,
        solveBudgetMillis: Long?,
        lpConfig: LpConfig,
        onEvent: ((SearchEvent) -> Unit)?,
    ) : this(
        annotatedParams = annotatedParams,
        executionOptions = ExecutionOptions.parse(engineParams),
        randomSeed = randomSeed,
        cancellation = cancellation,
        nodeBudget = nodeBudget,
        solveBudgetMillis = solveBudgetMillis,
        lpConfig = lpConfig,
        onEvent = onEvent,
    )
}

/** Resolved parameters for the annotation-following finite backtrack route. */
internal class FixedBacktrackPlan(
    val params: BacktrackParams,
    /** Whether the frontend should render parameters rather than execute them. */
    val dryRun: Boolean,
)

/** Resolve fixed-route policy without constructing a problem-specific solver or rendering frontend output. */
internal fun FinitePipeline.planFixedBacktrack(request: FixedBacktrackPlanRequest): FixedBacktrackPlan {
    val annotation = request.annotatedParams
    val base = annotation ?: BacktrackPresets.conflictDriven()
    val engineParams = request.executionOptions.reader()
    val dryRun = engineParams[ExecutionOption.dryRunSolver] ?: false
    val reproducible = engineParams[ExecutionOption.reproducible] == true
    val solveBudgetMillis = if (reproducible) null else request.solveBudgetMillis
    val params = applyFixedBacktrackParams(
        base.copy(
            randomSeed = request.randomSeed ?: base.randomSeed,
            cancellation = if (reproducible) request.cancellation.asWorkScheduled() else request.cancellation,
            nodeBudget = request.nodeBudget,
            solveBudgetMillis = solveBudgetMillis,
            propagationCancelFloor = if (solveBudgetMillis != null) 0 else base.propagationCancelFloor,
            onEvent = request.onEvent,
        ).withLp(lpConfig = request.lpConfig),
        engineParams,
        allowSelectors = annotation == null,
        tuning = request.executionOptions.tuning.backtrack,
    )
    // A model that states its own search owns the branch order, so the LP may bound it but never steer
    // it: LP-guided branching picks the variable before the configured selector is asked, which is the
    // one thing this route exists to prevent. The same rule `allowSelectors` applies to the selectors,
    // and applied after the overrides for the same reason — the annotation outranks a `--param`.
    val annotated = annotation != null
    return FixedBacktrackPlan(
        if (annotated) params.withLp(lpPlan = params.lpPlan.copy(branching = false)) else params,
        dryRun,
    )
}

/** Resolve portfolio policy without constructing a problem-specific engine or rendering frontend output. */
internal fun FinitePipeline.planPortfolio(request: PortfolioPlanRequest): PortfolioPlan {
    val mix = portfolioMix(request.engine)
    val params = request.executionOptions.reader()
    val lsResolution = if (mix != EngineMix.BACKTRACK) resolveLocalSearchRecipes(params) else LsResolution(null, false)
    if (lsResolution.dryRunSolver) return PortfolioPlan.LocalSearchDryRun(lsResolution.pool)

    val kind = if (request.optimize) Kind.COP else Kind.CSP
    val bt = if (mix != EngineMix.LOCAL_SEARCH) {
        resolveBtRecipes(params, kind, request.executionOptions.tuning.backtrack)
    } else {
        BtResolution(null, null)
    }
    if (mix == EngineMix.BACKTRACK && params[ExecutionOption.dryRunSolver] == true) {
        // The listing renders each arm as it would be built: the pinned or curated recipes, edited and budgeted.
        val rebuilt = bt.edit != null || request.nodeBudget != null
        val listed = bt.pool ?: if (rebuilt) BacktrackCatalog.factories(kind) else null
        val pool = listed?.map { factory -> { factory().editing(bt.edit).spending(request.nodeBudget) } }
        return PortfolioPlan.BacktrackDryRun(pool, kind)
    }

    return PortfolioPlan.Execute(
        buildPortfolioScenario(
            p = params,
            fallbackSeed = request.randomSeed,
            cores = request.cores,
            kind = kind,
            defaultEngine = mix,
            defaultArms = request.defaultArms,
            lpCeiling = request.lpCeiling,
            lsPool = lsResolution.pool,
            btPool = bt.pool,
            btEdit = bt.edit,
            nodeBudget = request.nodeBudget,
            annotationArm = request.annotationArm?.copy(nodeBudget = request.nodeBudget),
            portfolioTuning = request.executionOptions.tuning.portfolio,
        ).copy(toleranceCheck = request.toleranceCheck),
    )
}
