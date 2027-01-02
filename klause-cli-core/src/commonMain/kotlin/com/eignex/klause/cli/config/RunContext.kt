package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.platformDebugStats
import com.eignex.klause.cli.stats.CliDebugStats
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.cli.stats.RunClock
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.util.Cancellation
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.WorkMeter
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
@InternalKlauseApi
class ClockDeadline(clock: RunClock, limitMs: Long) : Cancellation by clock.deadline(limitMs)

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
    @InternalKlauseApi
    val nodeBudgetOverride: NodeBudget? = null,
    val identity: CliIdentity = CliIdentity.DEFAULT,
) {
    @InternalKlauseApi
    var backendState: Any? = null

    val debugStats: CliDebugStats? = if (options.debug || debugEnabledByEnv) debugStatsFactory() else null

    val statistics: Boolean = options.statistics || debugStats != null

    val reproducible: Boolean = options.reproducible || options.engineParams.any { pair ->
        val eq = pair.indexOf('=')
        eq > 0 && pair.take(eq) == "reproducible" &&
            pair.substring(eq + 1).lowercase() in setOf("true", "1", "on", "yes")
    }

    val nodeBudget: NodeBudget? = nodeBudgetOverride ?: options.nodeLimit?.let(::NodeBudget)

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
        if (reproducible) ExecutionControl.workScheduled(raw) else raw
    }

    fun sourceOverrides(declared: SourceSemantics): SemanticOverrides {
        val (overrides, resolved) = resolveSourceOverrides(declared, options)
        sourceSemantics = resolved
        return overrides
    }

    fun resetInvocationStatistics() {
        loadElapsedMs = null
        frontendRouting = null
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
