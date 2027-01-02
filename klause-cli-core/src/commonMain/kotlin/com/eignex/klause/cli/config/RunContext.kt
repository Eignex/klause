package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.platformDebugStats
import com.eignex.klause.cli.stats.CliDebugStats
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.process.printErrorLine

@InternalKlauseApi
class RoutingPreparationScope(containing: ExecutionControl, private var meter: WorkMeter?) : AutoCloseable {
    val control = containing.withAccounting(object : ExecutionControl() {
        override val accounting get() = meter
    })

    override fun close() {
        // Retained source invocations keep the containing stop, not the preparation ledger.
        meter = null
    }
}

// A script query inherits the invocation's clock deadline but owns its polling countdown.
private class ClockDeadline(clock: RunClock, limitMs: Long) : Cancellation by clock.deadline(limitMs)

// Per-run live execution state derived from immutable `CliOptions`.
// Holds invocation-scoped deadlines, budgets, cancellation tokens, diagnostics, and timing observations.
@InternalKlauseApi
class RunContext(
    val options: CliOptions = CliOptions(),
    val config: KlauseConfig = KlauseConfig.DEFAULT,
    val clock: RunClock = RunClock(),
    deadline: Cancellation? = null,
    diagnostic: (String) -> Unit = ::printErrorLine,
    val commentPrefix: String = "%",
    debugEnabledByEnv: Boolean = false,
    debugStatsFactory: () -> CliDebugStats = ::platformDebugStats,
    nodeBudgetOverride: NodeBudget? = null,
    val identity: CliIdentity = CliIdentity.DEFAULT,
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
        ?: options.timeLimitMs?.let { ClockDeadline(clock, it) }
        ?: Cancellation.Never

    // Asks the deadline itself, which the stop of a reproducible run does not expose.
    val timeLimitPassed: Boolean get() = options.timeLimitMs != null && invocationDeadline.isCancelled()

    // Some backends leave backendTimedOut false, so the shared deadline also identifies timeouts.
    fun budgetSpent(backendTimedOut: Boolean): Boolean = backendTimedOut || timeLimitPassed

    val invocationStop: ExecutionControl = run {
        val raw = object : ExecutionControl() {
            override fun isCancelled(): Boolean = invocationDeadline.isCancelled()
            override fun deadline() = invocationDeadline.deadline()
        }
        if (params.reproducible) ExecutionControl.workScheduled(raw) else raw
    }

    // Tracks presolve and routing work; automatic uses per-tier defaults, unlimited removes tier caps,
    // and an explicit limit bounds both phases while funding passes up to that limit.
    private val presolveAllowanceLazy = lazy {
        when (val setting = params.presolveWorkLimit) {
            AllowanceSetting.Automatic -> PresolveBudget()
            AllowanceSetting.Unlimited -> PresolveBudget().apply { enforceTierWorkLimits = false }
            is AllowanceSetting.Remaining -> PresolveBudget(setting.units)
        }
    }

    @InternalKlauseApi
    val presolveAllowanceInitialized: Boolean get() = presolveAllowanceLazy.isInitialized()

    val presolveBudget: PresolveBudget get() = presolveAllowanceLazy.value

    val routingToken: ExecutionControl by lazy {
        if (!params.openBoundProof) {
            ExecutionControl { true }
        } else {
            presolveBudget.passSlice(ROUTING_WORK_LIMIT, ROUTING_WORK_LIMIT, invocationStop)
        }
    }

    fun resolvedEngine(): FiniteEngine = options.resolvedEngine()

    fun routingCancellation(): ExecutionControl = routingToken

    // Required admission observes the containing stop while retaining the shared routing work ledger.
    // Wall-clock runs bind bounded polling so tight lowering loops amortize clock reads; explicit test
    // deadlines keep every poll live.
    fun routingPreparationCancellation(): RoutingPreparationScope = RoutingPreparationScope(
        if (!reproducible && invocationDeadline is ClockDeadline) {
            invocationStop.withBoundedPolling()
        } else {
            invocationStop
        },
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
    fun logRoute(invocation: PreparedSourceInvocation, elapsedMs: Long) {
        val reason = invocation.declineReason
        val lane = when {
            reason == null -> invocation.routeName
            invocation.executionKind == SourceExecutionKind.HEURISTIC -> resourceDeclineOutcome()
            else -> declinedRoutingOutcome(reason)
        }
        frontendRouting = CliRoutingStats(lane, elapsedMs)
        cliLogger(options.verbose, diagnostic, commentPrefix).v {
            "route: $lane in ${elapsedMs}ms" +
                if (presolveAllowanceInitialized) ", routing work ${presolveBudget.spent()}" else ""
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
