package com.eignex.klause.cli.config

import com.eignex.klause.backtrack.NodeBudget
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.cli.platformDebugStats
import com.eignex.klause.cli.stats.CliDebugStats
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.source.PolynomialRouteForm
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.util.process.printErrorLine
import com.eignex.util.process.processProperty
import kotlin.time.Duration.Companion.milliseconds

internal class RoutingPreparationScope(containing: ExecutionControl, private var meter: WorkMeter?) : AutoCloseable {
    val control = containing.withAccounting(object : ExecutionControl() {
        override val accounting get() = meter
    })

    override fun close() {
        // Retained source invocations keep the containing stop, not the preparation ledger.
        meter = null
    }
}

// Routing receives half of the remaining shared allowance; source preparation keeps the rest.
internal fun routingSlice(budget: PresolveBudget, solveStop: ExecutionControl): ExecutionControl =
    budget.slice((budget.remaining() / 2).coerceAtLeast(1L)) or solveStop

internal fun presolveWorkFor(budgetMs: Long): Long = if (budgetMs > Long.MAX_VALUE / PRESOLVE_WORK_PER_MS) {
    Long.MAX_VALUE
} else {
    budgetMs * PRESOLVE_WORK_PER_MS
}

// Per-run live execution state derived from immutable `CliOptions`.
// Holds invocation-scoped deadlines, budgets, cancellation tokens, diagnostics, and timing observations.
internal class RunContext(
    val options: CliOptions = CliOptions(),
    val config: KlauseConfig = KlauseConfig.DEFAULT,
    val deadlineAtMs: Long? = options.timeLimitMs?.let { nowMillis() + it },
    deadline: Cancellation? = null,
    private val presolveTimeCancellationOverride: ExecutionControl? = null,
    diagnostic: (String) -> Unit = ::printErrorLine,
    val commentPrefix: String = "%",
    debugEnabledByEnv: Boolean = false,
    debugStatsFactory: () -> CliDebugStats = ::platformDebugStats,
    nodeBudgetOverride: NodeBudget? = null,
) {
    val params: CliEngineParams = options.resolveParams()

    val debugStats: CliDebugStats? = if (options.debug || debugEnabledByEnv) debugStatsFactory() else null

    val statistics: Boolean = options.statistics || debugStats != null

    val reproducible: Boolean get() = params.reproducible

    val nodeBudget: NodeBudget? = nodeBudgetOverride ?: when (val setting = params.nodeLimit) {
        AllowanceSetting.Automatic, AllowanceSetting.Unlimited -> null
        is AllowanceSetting.Remaining -> NodeBudget(setting.units)
    }

    var diagnostic: (String) -> Unit = diagnostic
        private set

    var sourceSemantics: EffectiveSourceSemantics? = null

    // A positive feasibility tolerance solves numerically unless its exact envelope was requested.
    val numerical: Boolean get() = sourceSemantics?.effective?.feasibilityTolerance?.isExact == false &&
        !options.sourceOptions.linearToleranceEnvelope
    var loadElapsedMs: Long? = null
    var frontendRouting: CliRoutingStats? = null

    val invocationDeadline: Cancellation = deadline
        ?: deadlineAtMs?.let { Cancellation.after((it - nowMillis()).coerceAtLeast(0L).milliseconds) }
        ?: Cancellation.Never

    val invocationStop: ExecutionControl = run {
        val raw = object : ExecutionControl() {
            override fun isCancelled(): Boolean = invocationDeadline.isCancelled()
            override fun deadline() = invocationDeadline.deadline()
        }
        if (params.reproducible) ExecutionControl.workScheduled(raw) else raw
    }

    // One work allowance for routing and the source preparation after it; null when the cap is disabled.
    // Milliseconds derived from `-t` convert to work, so `-t` scales deterministic effort. The shared elapsed
    // ceiling stops preparation when the work calibration underestimates its cost.
    private val presolveAllowanceLazy = lazy {
        val explicit = processProperty(CliKnobs.presolveBudgetMs)?.toLongOrNull()
        val fraction = processProperty(CliKnobs.presolveBudgetFraction)?.toDoubleOrNull()
            ?: DEFAULT_PRESOLVE_BUDGET_FRACTION
        val budgetMs = explicit ?: if (params.reproducible) {
            DEFAULT_PRESOLVE_BUDGET_MS
        } else {
            derivedPresolveBudgetMs(options.timeLimitMs, fraction)
        }
        val budget = when (val setting = params.presolveWorkLimit) {
            AllowanceSetting.Automatic -> if (budgetMs <= 0L) null else PresolveBudget(presolveWorkFor(budgetMs))
            AllowanceSetting.Unlimited -> null
            is AllowanceSetting.Remaining -> PresolveBudget(setting.units)
        }
        val timeCancel = presolveTimeCancellationOverride ?: if (params.reproducible || budgetMs <= 0L) {
            ExecutionControl.Never
        } else {
            ExecutionControl.after(budgetMs.milliseconds)
        }
        budget to timeCancel
    }

    internal val presolveAllowanceInitialized: Boolean get() = presolveAllowanceLazy.isInitialized()

    val presolveBudget: PresolveBudget? get() = presolveAllowanceLazy.value.first

    val presolveTimeCancellation: ExecutionControl get() = presolveAllowanceLazy.value.second

    val routingToken: ExecutionControl by lazy {
        if (!params.openBoundProof) {
            ExecutionControl { true }
        } else {
            val phaseStop = presolveTimeCancellation or invocationStop
            presolveBudget?.let { routingSlice(it, phaseStop) } ?: phaseStop
        }
    }

    fun resolvedEngine(): FiniteEngine = options.resolvedEngine()

    fun routingCancellation(): ExecutionControl = routingToken

    // Required admission observes the containing stop while retaining the shared routing work ledger.
    fun routingPreparationCancellation(): RoutingPreparationScope = RoutingPreparationScope(
        invocationStop,
        routingToken.accounting,
    )

    fun sourceOverrides(declared: SourceSemantics): SemanticOverrides {
        val (overrides, resolved) = resolveSourceOverrides(declared, options)
        sourceSemantics = resolved
        return overrides
    }

    fun resetInvocationStatistics() {
        loadElapsedMs = null
        frontendRouting = null
    }

    // The elapsed ceiling can stop routing before its work allowance is exhausted, so both are logged.
    fun logRoute(route: SourceProblemRoute, elapsedMs: Long) {
        val lane = when (route) {
            is SourceProblemRoute.Polynomial -> when (route.form) {
                PolynomialRouteForm.FACTOR_MODEL -> "polynomial"
                PolynomialRouteForm.EXACT_OBJECTIVE, PolynomialRouteForm.ATTACHED_FORMULA -> "native-formula"
            }
            is SourceProblemRoute.IntegerPolynomial, is SourceProblemRoute.Functions -> "native-formula"
            is SourceProblemRoute.Declined -> declinedRoutingOutcome(route.reason)
            is SourceProblemRoute.Finite -> "finite"
            is SourceProblemRoute.OpenTheory -> "open"
            is SourceProblemRoute.UnsupportedOpen -> if (route.preparedPlan.decline == PreparedPlanDecline.RESOURCE) {
                resourceDeclineOutcome()
            } else {
                "unsupported"
            }
            SourceProblemRoute.Refuted -> "refuted"
        }
        frontendRouting = CliRoutingStats(lane, elapsedMs)
        cliLogger(options.verbose, diagnostic, commentPrefix).v {
            "route: $lane in ${elapsedMs}ms" + presolveBudget?.let { ", routing work ${it.spent()}" }.orEmpty()
        }
    }

    private fun declinedRoutingOutcome(reason: TerminationReason): String = when (reason) {
        TerminationReason.Timeout -> "timeout"
        TerminationReason.Cancelled -> "cancelled"
        TerminationReason.BudgetExhausted -> "budget-exhausted"
        TerminationReason.Unsupported -> "unsupported"
        else -> "declined"
    }

    private fun resourceDeclineOutcome(): String = when {
        invocationStop.deadline()?.hasPassedNow() == true -> "timeout"
        invocationStop() -> "cancelled"
        else -> "budget-exhausted"
    }

    fun <T> withDiagnostic(emit: (String) -> Unit, block: () -> T): T {
        val previous = diagnostic
        diagnostic = emit
        return try {
            block()
        } finally {
            diagnostic = previous
        }
    }
}
