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
import com.eignex.util.process.processProperty
import kotlin.time.Duration.Companion.milliseconds
import kotlin.time.TimeSource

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

// Routing receives half of the remaining shared allowance; source preparation keeps the rest.
internal fun routingSlice(budget: PresolveBudget, solveStop: ExecutionControl): ExecutionControl =
    budget.slice((budget.remaining() / 2).coerceAtLeast(1L)) or solveStop

@InternalKlauseApi
fun presolveWorkFor(budgetMs: Long): Long = if (budgetMs > Long.MAX_VALUE / PRESOLVE_WORK_PER_MS) {
    Long.MAX_VALUE
} else {
    budgetMs * PRESOLVE_WORK_PER_MS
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
    private val presolveTimeCancellationOverride: ExecutionControl? = null,
    diagnostic: (String) -> Unit = ::printErrorLine,
    val commentPrefix: String = "%",
    debugEnabledByEnv: Boolean = false,
    debugStatsFactory: () -> CliDebugStats = ::platformDebugStats,
    nodeBudgetOverride: NodeBudget? = null,
    private val phaseTimeSource: TimeSource.WithComparableMarks = TimeSource.Monotonic,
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

    // Both phases draw from the same work allowance, even when required admission outlasts optional routing.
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
        budget to budgetMs
    }

    @InternalKlauseApi
    val presolveAllowanceInitialized: Boolean get() = presolveAllowanceLazy.isInitialized()

    val presolveBudget: PresolveBudget? get() = presolveAllowanceLazy.value.first

    // The elapsed ceiling protects search from underpriced work in each phase. Routing and lowering
    // can use the entire routing window before presolve gets its first chance to run.
    private fun phaseTimeCancellation(): ExecutionControl {
        presolveTimeCancellationOverride?.let { return it }
        val budgetMs = presolveAllowanceLazy.value.second
        if (params.reproducible || budgetMs <= 0L) return ExecutionControl.Never
        return ExecutionControl.phaseUntil(phaseTimeSource.markNow() + budgetMs.milliseconds)
    }

    val presolveTimeCancellation: ExecutionControl by lazy { phaseTimeCancellation() }

    val routingToken: ExecutionControl by lazy {
        if (!params.openBoundProof) {
            ExecutionControl { true }
        } else {
            val phaseStop = phaseTimeCancellation() or invocationStop
            presolveBudget?.let { routingSlice(it, phaseStop) } ?: phaseStop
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
