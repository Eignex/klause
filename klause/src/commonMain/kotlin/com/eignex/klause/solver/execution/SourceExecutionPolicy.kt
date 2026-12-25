package com.eignex.klause.solver.execution

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.config.pipelineConfigError
import com.eignex.klause.engine.SearchEvent
import com.eignex.klause.lp.bounding.LpConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.portfolio.ArmFault
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolveTuning
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptionScope
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.FiniteSolveShape
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.autoArms
import com.eignex.klause.solver.source.presolve
import com.eignex.klause.util.ExecutionControl

/** Caller policy captured independently of source declarations and resolved before worker construction. */
class SourceExecutionPolicy(
    lpCeiling: LpConfig? = null,
    portfolioLpCeiling: LpConfig? = null,
    /** Application default recipe count for portfolio routes; explicit arm settings take precedence. */
    val portfolioArms: Int? = null,
    /** Requested zero-objective LP pricing, absent when the application uses the library default. */
    val zeroObjectivePricing: LpZeroObjectivePricing? = null,
    /** Whether the caller explicitly selected a presolve emphasis override. */
    val explicitPresolve: Boolean = false,
) {
    /** Requested optional LP ceiling, including per-technique overrides. */
    val lpCeiling: LpConfig? = lpCeiling?.let {
        LpConfig(it.emphasis, it.overrides.toMap(), it.sourcePreparation)
    }

    /** Application default LP ceiling for portfolio routes. */
    val portfolioLpCeiling: LpConfig? = portfolioLpCeiling?.let {
        LpConfig(it.emphasis, it.overrides.toMap(), it.sourcePreparation)
    }

    init {
        if (portfolioArms != null && portfolioArms <= 0) {
            pipelineConfigError("portfolio arm count must be positive")
        }
    }

    /** Bind finite defaults and explicit overrides while retaining the caller's hooks and containing allowances. */
    fun finiteRequest(
        shape: FiniteSolveShape,
        engine: FiniteEngine,
        presolveConfig: PresolveConfig = PresolveConfig.DEFAULT,
        solutionSetSensitive: Boolean = false,
        cancellation: ExecutionControl = ExecutionControl.Never,
        presolveCancellation: ExecutionControl = cancellation,
        presolveBudget: PresolveBudget? = null,
        cores: Int = 1,
        executionOptions: ExecutionOptions = ExecutionOptions(),
        randomSeed: Long? = null,
        nodeBudget: NodeBudget? = null,
        solveBudgetMillis: Long? = null,
        allSolutions: Boolean = false,
        solutionCap: Long? = null,
        deadlineExceeded: () -> Boolean = { false },
        onEvent: ((SearchEvent) -> Unit)? = null,
        onPortfolioEvent: ((worker: String, event: SearchEvent) -> Unit)? = null,
        onPortfolioFault: ((ArmFault) -> Unit)? = null,
        prepareOnly: Boolean = false,
        toleranceCheck: ((Sample) -> Boolean)? = null,
    ): FiniteSolveRequest {
        validateCores(engine, cores)
        val bound = executionOptions.bound
        val basePresolve = if (executionOptions.tuning.presolve != PresolveTuning.DEFAULT) {
            presolveConfig.withTuning(executionOptions.tuning.presolve)
        } else {
            presolveConfig
        }
        val preparation = bound.presolve(basePresolve)
        val seed = bound[ExecutionOption.seed] ?: randomSeed ?: 0L
        val preparationOnly = bound[ExecutionOption.dryRunPresolve] == true || prepareOnly
        val search = executionOptions.without(ExecutionOptionScope.PRESOLVE).without(ExecutionOption.dryRunPresolve)
        return FiniteSolveRequest(
            shape, engine, preparation.config, explicitPresolve, solutionSetSensitive,
            cancellation, presolveCancellation, presolveBudget, cores,
            options(engine, search),
            seed, arms(engine, cores), lpConfig(engine),
            zeroObjectivePricing ?: LpZeroObjectivePricing.MIN_BOUND_SUPPORT, nodeBudget,
            solveBudgetMillis.takeIf { engine == FiniteEngine.FIXED }, allSolutions, solutionCap,
            deadlineExceeded, onEvent, onPortfolioEvent, onPortfolioFault, preparationOnly, toleranceCheck,
        )
    }

    internal fun validateCores(engine: FiniteEngine, cores: Int) {
        require(cores > 0)
        if (engine == FiniteEngine.FIXED && cores > 1) {
            pipelineConfigError("engine 'fixed' is single-core; use 'backtrack' for a parallel pool")
        }
    }

    internal fun validate(
        kind: SourceExecutionKind,
        engine: FiniteEngine,
        presolveTuning: Boolean = false,
        prepareOnly: Boolean = false,
        presolveConfig: PresolveConfig? = null,
        canonicalPolynomial: Boolean = false,
    ) {
        if (prepareOnly && kind !in setOf(SourceExecutionKind.FINITE, SourceExecutionKind.LINEAR)) {
            pipelineConfigError(
                "dry-run-presolve requires finite or linear source execution; selected ${kind.name.lowercase()}",
            )
        }
        val finite = kind == SourceExecutionKind.FINITE || kind == SourceExecutionKind.REFUTED
        if (!finite) {
            if (lpCeiling != null || (engine != FiniteEngine.FIXED && portfolioLpCeiling != null)) {
                pipelineConfigError("--lp requires finite source execution; selected ${kind.name.lowercase()}")
            }
            if (zeroObjectivePricing != null) {
                pipelineConfigError("--lp-pricing requires finite source execution; selected ${kind.name.lowercase()}")
            }
            if (engine != FiniteEngine.FIXED && portfolioArms != null) {
                pipelineConfigError("portfolio arm defaults do not apply to source ${kind.name.lowercase()}")
            }
        }
        val disabled = presolveConfig?.let {
            it.emphasis == PresolveEmphasis.OFF && it.overrides.values.none { enabled -> enabled }
        } == true
        if ((explicitPresolve || presolveTuning) && !finite && kind != SourceExecutionKind.LINEAR &&
            !canonicalPolynomial && !disabled
        ) {
            pipelineConfigError(
                "individual presolve reductions require a canonical factor model; selected ${kind.name.lowercase()}",
            )
        }
        if (finite) lpConfig(engine)
    }

    internal fun options(engine: FiniteEngine, options: ExecutionOptions): ExecutionOptions =
        if (engine != FiniteEngine.FIXED && portfolioArms != null && !options.explicitArms) {
            options.overriddenBy(ExecutionOptions(ExecutionOption.arms(portfolioArms)))
        } else {
            options
        }

    internal fun arms(engine: FiniteEngine, cores: Int, fallback: Int = autoArms(cores)): Int =
        if (engine == FiniteEngine.FIXED) 1 else portfolioArms ?: fallback

    internal fun lpConfig(engine: FiniteEngine, fallback: LpConfig? = null): LpConfig {
        if (engine == FiniteEngine.FIXED) {
            if (lpCeiling != null &&
                (lpCeiling.emphasis != LpEmphasis.OFF || lpCeiling.overrides.values.any { it })
            ) {
                pipelineConfigError("--lp: engine 'fixed' accepts only off")
            }
            return lpCeiling?.takeIf { it.sourcePreparation != null } ?: LpConfig.OFF
        }
        val ceiling = lpCeiling ?: portfolioLpCeiling
        return if (fallback != null && ceiling != null) {
            fallback.cappedUnder(ceiling)
        } else {
            fallback ?: ceiling ?: LpConfig.AGGRESSIVE
        }
    }
}
