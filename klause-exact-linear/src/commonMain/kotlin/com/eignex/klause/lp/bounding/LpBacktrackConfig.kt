package com.eignex.klause.lp.bounding

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.arithmetic.nonlinear.ExactRationalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRelaxationConfig
import com.eignex.klause.backtrack.BacktrackRelaxationHandle
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.backtrack.ClausePrimalEliminator
import com.eignex.klause.lp.LpTuning
import com.eignex.klause.lp.backtrack.LpBacktrackRelaxationProvider
import com.eignex.klause.lp.cut.CutExchange
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.util.ExecutionControl

/**
 * LP-relaxation and cut-exchange configuration carried on [BacktrackParams.relaxation].
 *
 *  - [lpConfig] — emphasis-driven selector resolved against the problem's structure by [LpAutoConfig.resolve];
 *    resolved flags are OR-ed onto [lpPlan]. `null` (default) uses [lpPlan] verbatim.
 *  - [lpPlan] — per-technique LP-relaxation plan; the default is all off.
 *  - [cutExchange] — globally valid LP cut exchange invoked at each restart boundary.
 */
data class LpBacktrackConfig(
    val lpConfig: LpConfig? = null,
    val lpPlan: LpPlan = LpPlan(),
    val cutExchange: CutExchange? = null,
) : BacktrackRelaxationConfig {
    override val isActive: Boolean
        get() = lpConfig != null || !lpPlan.hasDefaultNumericalSettings()

    override val exchangesExternalState: Boolean
        get() = cutExchange != null

    override val permitsCumulativeUnarySubsets: Boolean
        get() = lpPlan.copy(branching = true, rootCutHarvest = true).hasDefaultNumericalSettings() &&
            lpConfig.let { config ->
                config == null || (config.emphasis == LpEmphasis.OFF && config.overrides.values.none { it })
            }

    override fun withoutExternalState(): BacktrackRelaxationConfig? =
        if (cutExchange == null) {
            this
        } else {
            copy(cutExchange = null).takeIf { it.lpConfig != null || it.lpPlan != LpPlan() }
        }

    override fun describe(): String = lpConfig?.let { "config" }
        ?: if (lpPlan.bounding) "bounding${if (lpPlan.variableShaving) "+shave" else ""}" else "off"

    override fun runtimeHandle(): BacktrackRelaxationHandle =
        BacktrackRelaxationHandle(LpBacktrackRelaxationProvider(LpSolveContext.Production))
}

/** Emphasis-driven LP-relaxation selector configured on these params, or `null` when unset. */
val BacktrackParams.lpConfig: LpConfig?
    get() = (relaxation as? LpBacktrackConfig)?.lpConfig

/** Per-technique LP-relaxation plan configured on these params, defaulting to [LpPlan]. */
val BacktrackParams.lpPlan: LpPlan
    get() = (relaxation as? LpBacktrackConfig)?.lpPlan ?: LpPlan()

/** Globally valid LP cut exchange configured on these params, or `null` when unset. */
val BacktrackParams.cutExchange: CutExchange?
    get() = (relaxation as? LpBacktrackConfig)?.cutExchange

/** Return a copy of these params with updated LP-relaxation and cut-exchange settings. */
fun BacktrackParams.withLp(
    lpConfig: LpConfig? = this.lpConfig,
    lpPlan: LpPlan = this.lpPlan,
    cutExchange: CutExchange? = this.cutExchange,
): BacktrackParams {
    val config = if (lpConfig == null && lpPlan == LpPlan() && cutExchange == null) {
        null
    } else {
        LpBacktrackConfig(lpConfig, lpPlan, cutExchange)
    }
    return copy(relaxation = config)
}

/** The LP-bounding runtime's slice of these params (see [LpParams]) — what `LpEngine` consumes. */
fun BacktrackParams.lpParams(): LpParams {
    val plan = lpPlan
    val remaining = nodeBudget?.decisionsLeft()
    val perNode = plan.boundMaxOpsPerNode
    val horizon = when {
        remaining == null || perNode <= 0L -> null
        remaining > Long.MAX_VALUE / perNode -> Long.MAX_VALUE
        else -> remaining * perNode
    }
    return LpParams(plan, lpConfig, cancellation, solveBudgetMillis, randomSeed)
        .withComponentReuseWorkHorizon(horizon)
}

/** Construct a [BacktrackSolver] equipped with exact LP relaxation and continuous leaf completion. */
fun BacktrackSolver.Companion.withLp(problem: BakedProblem): BacktrackSolver = BacktrackSolver(
    problem,
    relaxation = LpBacktrackRelaxationProvider(LpSolveContext.Production),
)

@InternalKlauseApi
fun BacktrackSolver.Companion.withLp(
    problem: BakedProblem,
    solveContext: LpSolveContext = LpSolveContext.Production,
    nativeProjection: PropagationProblem? = null,
    tuning: BacktrackTuning = BacktrackTuning.DEFAULT,
    lpTuning: LpTuning = LpTuning.DEFAULT,
    clauseEliminator: ClausePrimalEliminator? = null,
    realArithmetic: (ExecutionControl) -> ExactRationalArithmetic = ::ExactRationalArithmetic,
): BacktrackSolver = BacktrackSolver(
    problem,
    nativeProjection = nativeProjection,
    tuning = tuning,
    relaxation = LpBacktrackRelaxationProvider(solveContext, lpTuning, realArithmetic),
    clauseEliminator = clauseEliminator,
)
