package com.eignex.klause.solver.pipeline.finite

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackPresets
import com.eignex.klause.backtrack.BacktrackRecipe
import com.eignex.klause.backtrack.selector.FirstFailComparisonClauses
import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.IndomainMinSubstitutedTrue
import com.eignex.klause.backtrack.toBacktrackParams
import com.eignex.klause.factor.scheduling.Cumulative
import com.eignex.klause.factor.scheduling.Diffn
import com.eignex.klause.ir.Problem
import com.eignex.klause.localsearch.strategy.LocalSearchRecipe
import com.eignex.klause.lp.bounding.lpPlan
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.portfolio.BacktrackCatalog
import com.eignex.klause.portfolio.EngineMix
import com.eignex.klause.portfolio.Kind
import com.eignex.klause.portfolio.PortfolioScenario
import com.eignex.klause.portfolio.withOverrides
import com.eignex.klause.solver.source.BtResolution
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.LsResolution
import com.eignex.klause.solver.source.applyFixedBacktrackParams
import com.eignex.klause.solver.source.buildPortfolioScenario
import com.eignex.klause.solver.source.resolveBtRecipes
import com.eignex.klause.solver.source.resolveLocalSearchRecipes
import com.eignex.klause.util.ExecutionControl

/** A resolved finite portfolio route, before a problem is materialized into workers. */
internal sealed class PortfolioPlan {
    /** Construct this scenario and execute it through the finite portfolio executor. */
    class Execute(
        val scenario: PortfolioScenario,
        // Internal presolve first-fail hints stay off scenario.btEdit so caller-override checks stay false.
        val presolveBtEdit: ((BacktrackParams) -> BacktrackParams)? = null,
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

// This route promises the annotation's own branching and value order, so it drops the guidance,
// phase saving, and restarts that portfolio arms add.
private fun FiniteExecutionRequest.fixedAnnotation(): BacktrackParams? =
    searchHints?.copy(solutionGuided = false)
        ?.toBacktrackParams(problem.numBoolVars, problem.numIntVars)
        ?.copy(lubyRestartBase = null, phaseSaving = false)

private fun Problem.fixedCumulativeScheduling(): Boolean {
    if (numRealVars != 0) return false
    var found = false
    for (factor in factors) {
        if (factor is Diffn) return false
        if (factor !is Cumulative) continue
        if (factor.presents.isNotEmpty() || factor.durationVars.isNotEmpty() ||
            factor.resourceVars.isNotEmpty() || factor.capacityVar >= 0
        ) return false
        found = true
    }
    return found
}

/** Resolved parameters for the annotation-following finite backtrack route. */
internal class FixedBacktrackPlan(
    val params: BacktrackParams,
    /** Whether the frontend should render parameters rather than execute them. */
    val dryRun: Boolean,
)

/** Resolve fixed-route policy without constructing a problem-specific solver or rendering frontend output. */
internal fun FinitePipeline.planFixedBacktrack(request: FiniteExecutionRequest): FixedBacktrackPlan {
    val settings = request.settings
    val annotation = request.fixedAnnotation()
    val costAware = request.optimize && request.problem.fixedCumulativeScheduling()
    val base = annotation ?: BacktrackPresets.conflictDriven()
    val engineParams = settings.executionOptions.reader()
    val dryRun = engineParams[ExecutionOption.dryRunSolver] ?: false
    val reproducible = engineParams[ExecutionOption.reproducible] == true
    val solveBudgetMillis = if (reproducible) null else settings.solveBudgetMillis
    val params = applyFixedBacktrackParams(
        base.copy(
            randomSeed = settings.randomSeed ?: base.randomSeed,
            cancellation = if (reproducible) {
                ExecutionControl.workScheduled(request.cancellation)
            } else {
                request.cancellation
            },
            nodeBudget = request.nodeBudget,
            solveBudgetMillis = solveBudgetMillis,
            propagationCancelFloor = if (solveBudgetMillis != null) 0 else base.propagationCancelFloor,
            onEvent = settings.onEvent,
            costAwarePropagation = costAware,
        ).withLp(lpConfig = settings.lpConfig),
        engineParams,
        tuning = settings.executionOptions.tuning.backtrack,
    )
    // A model that states its own search owns the branch order, so the LP may bound it but never steer
    // it: LP-guided branching picks the variable before the configured selector is asked, which is the
    // one thing this route exists to prevent.
    val annotated = annotation != null
    return FixedBacktrackPlan(
        if (annotated) params.withLp(lpPlan = params.lpPlan.copy(branching = false)) else params,
        dryRun,
    )
}

internal fun composeBtEdit(
    first: ((BacktrackParams) -> BacktrackParams)?,
    second: ((BacktrackParams) -> BacktrackParams)?,
): ((BacktrackParams) -> BacktrackParams)? = when {
    first == null -> second
    second == null -> first
    else -> { params -> second(first(params)) }
}

/** Resolve portfolio policy without constructing a problem-specific engine or rendering frontend output. */
internal fun FinitePipeline.planPortfolio(request: FiniteExecutionRequest): PortfolioPlan {
    val settings = request.settings
    val annotation = request.searchHints?.toBacktrackParams(request.problem.numBoolVars, request.problem.numIntVars)
    val mix = portfolioMix(settings.engine)
    val params = settings.executionOptions.reader()
    val lsResolution = if (mix != EngineMix.BACKTRACK) resolveLocalSearchRecipes(params) else LsResolution(null, false)
    if (lsResolution.dryRunSolver) return PortfolioPlan.LocalSearchDryRun(lsResolution.pool)

    val kind = if (request.optimize) Kind.COP else Kind.CSP
    val bt = if (mix != EngineMix.LOCAL_SEARCH) {
        resolveBtRecipes(params, kind, settings.executionOptions.tuning.backtrack)
    } else {
        BtResolution(null, null)
    }
    val subBools = request.substitutedBools
    val expBools = request.expandedBools
    val presolveBtEdit: ((BacktrackParams) -> BacktrackParams)? = if (subBools == null && expBools == null) {
        null
    } else {
        { p: BacktrackParams ->
            if (p.variableSelector is FirstFailComparisonClauses) {
                val varSel = if (expBools != null) FirstFailComparisonClauses(expBools) else p.variableSelector
                val valSel = if (subBools != null && p.valueSelector === IndomainMin) {
                    IndomainMinSubstitutedTrue(subBools)
                } else {
                    p.valueSelector
                }
                p.copy(variableSelector = varSel, valueSelector = valSel)
            } else {
                p
            }
        }
    }
    if (mix == EngineMix.BACKTRACK && params[ExecutionOption.dryRunSolver] == true) {
        // The listing renders each arm as it would be built: the pinned or curated recipes, edited and budgeted.
        val dryRunEdit = composeBtEdit(presolveBtEdit, bt.edit)
        val budget = request.nodeBudget
        val rebuilt = dryRunEdit != null || budget != null
        val listed = bt.pool ?: if (rebuilt) BacktrackCatalog.factories(kind) else null
        val pool = listed?.map { factory -> { factory().withOverrides(budget = budget, edit = dryRunEdit) } }
        return PortfolioPlan.BacktrackDryRun(pool, kind)
    }

    return PortfolioPlan.Execute(
        buildPortfolioScenario(
            p = params,
            fallbackSeed = settings.randomSeed,
            cores = settings.cores,
            kind = kind,
            defaultEngine = mix,
            defaultArms = settings.defaultArms,
            lpCeiling = settings.lpConfig,
            lsPool = lsResolution.pool,
            btPool = bt.pool,
            btEdit = bt.edit,
            nodeBudget = request.nodeBudget,
            annotationArm = annotation?.copy(nodeBudget = request.nodeBudget),
            portfolioTuning = settings.executionOptions.tuning.portfolio,
            lpTuning = settings.executionOptions.tuning.lp,
        ).copy(toleranceCheck = request.toleranceCheck),
        presolveBtEdit = presolveBtEdit,
    )
}
