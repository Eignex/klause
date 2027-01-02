package com.eignex.klause.cli.config

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.cli.usageError
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.presolve.PresolveBudget
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.resources.NodeBudget
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.util.ExecutionControl
import com.eignex.klause.util.withBoundedPolling
import com.eignex.util.process.processProperty

// `KLAUSE_ENGINE` lets a packaged image ship a different default; `-e` and `-f` override it.
@InternalKlauseApi
fun defaultEngine(): FiniteEngine = processProperty(CliKnobs.engine)
    ?.let { FiniteEngine.of(it.trim()) ?: usageError("unknown KLAUSE_ENGINE `$it`; expected ${engineIds()}") }
    ?: FiniteEngine.DEFAULT

@InternalKlauseApi
fun engineIds(): String = FiniteEngine.entries.joinToString(" | ") { it.id }

@InternalKlauseApi
fun CliOptions.resolvedEngine(): FiniteEngine = engine
    ?.let { FiniteEngine.of(it.trim()) ?: usageError("unknown engine `$it`; expected ${engineIds()}") }
    ?: if (freeSearch) FiniteEngine.BACKTRACK else defaultEngine()

@InternalKlauseApi
fun CliOptions.resolveParams(): CliEngineParams = CliEngineParams.parse(engineParams, reproducible, tuningOverrides)

@InternalKlauseApi
class CliEngineParams private constructor(
    val openBoundProof: Boolean,
    val reproducible: Boolean,
    val presolveWorkLimit: AllowanceSetting,
    val nodeLimit: AllowanceSetting,
    val dryRunPresolve: Boolean,
    val solverParams: List<String>,
    val tuningOverrides: List<String>,
) {
    val executionOptions = ExecutionOptions.parse(solverParams).withTuning(tuningOverrides)

    @InternalKlauseApi
    companion object {
        // Read here and not forwarded: the CLI turns each into a budget or a request field of its own.
        private val consumed = setOf(
            ExecutionOption.openBoundProof.id, ExecutionOption.presolveWorkLimit.id, ExecutionOption.nodeLimit.id,
        )

        // Read here and forwarded as well.
        private val shared = setOf(ExecutionOption.reproducible.id, ExecutionOption.dryRunPresolve.id)

        fun parse(
            rawParams: List<String>, reproducibleFlag: Boolean, tuningOverrides: List<String> = emptyList(),
        ): CliEngineParams {
            val owned = mutableMapOf<String, MutableList<String>>()
            val forwarded = mutableListOf<String>()
            for (pair in rawParams) {
                val eq = pair.indexOf('=')
                if (eq <= 0) usageError("malformed engine param `$pair`; expected key=value")
                val key = pair.take(eq)
                if (key in consumed ||
                    key in shared) owned.getOrPut(key) { mutableListOf() }.add(pair.substring(eq + 1))
                if (key !in consumed) forwarded.add(pair)
            }
            val openBoundProof = booleanSetting(ExecutionOption.openBoundProof, owned) ?: true
            val presolveWork =
                allowanceSetting(ExecutionOption.presolveWorkLimit.id, owned, ExecutionOption.presolveWorkLimit::read)
            val nodes = allowanceSetting(ExecutionOption.nodeLimit.id, owned, ExecutionOption.nodeLimit::read)
            val reproducible = booleanSetting(ExecutionOption.reproducible, owned)
            val reproducibleKey = ExecutionOption.reproducible.id
            if (reproducibleFlag &&
                reproducible == false) usageError("--reproducible conflicts with --param $reproducibleKey=false")
            if (reproducibleFlag && reproducible == null) forwarded.add("$reproducibleKey=true")
            val prepareOnly =
                owned[ExecutionOption.dryRunPresolve.id]?.last()?.let(ExecutionOption.dryRunPresolve::read) ?: false
            return CliEngineParams(openBoundProof, reproducibleFlag || reproducible == true,
                presolveWork, nodes, prepareOnly, forwarded, tuningOverrides.toList())
        }
    }
}

private fun booleanSetting(option: ExecutionOption<Boolean>, owned: Map<String, List<String>>): Boolean? {
    val values = owned[option.id].orEmpty().map { option.read(it) }.distinct()
    if (values.size > 1) usageError("engine param `${option.id}` cannot be set to conflicting values")
    return values.singleOrNull()
}

// A value the option does not accept is a usage error of the command line.
internal fun <T> ExecutionOption<T>.read(raw: String): T = try {
    parse(raw)
} catch (failure: PipelineConfigException) {
    usageError(failure.message.orEmpty())
}

internal class SolverRunState(context: RunContext) {
    val params: CliEngineParams = context.options.resolveParams()
    val nodeBudget: NodeBudget? =
        context.nodeBudget ?: (params.nodeLimit as? AllowanceSetting.Remaining)?.let { NodeBudget(it.units) }
    private val presolveAllowanceLazy = lazy {
        when (val setting = params.presolveWorkLimit) {
            AllowanceSetting.Automatic -> PresolveBudget()
            AllowanceSetting.Unlimited -> PresolveBudget().apply { enforceTierWorkLimits = false }
            is AllowanceSetting.Remaining -> PresolveBudget(setting.units)
        }
    }
    val presolveAllowanceInitialized: Boolean get() = presolveAllowanceLazy.isInitialized()
    val presolveBudget: PresolveBudget get() = presolveAllowanceLazy.value
    val routingToken: ExecutionControl by lazy {
        if (!params.openBoundProof) ExecutionControl { true }
        else presolveBudget.passSlice(ROUTING_WORK_LIMIT, ROUTING_WORK_LIMIT, context.invocationStop)
    }
}

private fun RunContext.solverState(): SolverRunState =
    (backendState as? SolverRunState) ?: SolverRunState(this).also { backendState = it }

@InternalKlauseApi val RunContext.params: CliEngineParams get() = solverState().params

@InternalKlauseApi
val RunContext.presolveAllowanceInitialized: Boolean get() = solverState().presolveAllowanceInitialized

@InternalKlauseApi val RunContext.presolveBudget: PresolveBudget get() = solverState().presolveBudget

@InternalKlauseApi val RunContext.effectiveNodeBudget: NodeBudget? get() = solverState().nodeBudget

@InternalKlauseApi fun RunContext.resolvedEngine(): FiniteEngine = options.resolvedEngine()

@InternalKlauseApi fun RunContext.routingCancellation(): ExecutionControl = solverState().routingToken

// Required admission observes the containing stop while retaining the shared routing work ledger.
// Wall-clock runs bind bounded polling so tight lowering loops amortize clock reads; explicit test
// deadlines keep every poll live.
@InternalKlauseApi
fun RunContext.routingPreparationCancellation(): RoutingPreparationScope = RoutingPreparationScope(
    if (!reproducible && invocationDeadline is ClockDeadline) invocationStop.withBoundedPolling() else invocationStop,
    solverState().routingToken.accounting,
)

// The elapsed ceiling can stop routing before its work allowance is exhausted, so both are logged.
@InternalKlauseApi
fun RunContext.logRoute(invocation: PreparedSourceInvocation, elapsedMs: Long) {
    val reason = invocation.declineReason
    val lane = when {
        reason == null -> invocation.routeName
        invocation.executionKind == SourceExecutionKind.HEURISTIC -> when {
            invocationStop.deadline()?.hasPassedNow() == true -> "timeout"
            invocationStop() -> "cancelled"
            else -> "budget-exhausted"
        }
        else -> when (reason) {
            TerminationReason.Timeout -> "timeout"
            TerminationReason.Cancelled -> "cancelled"
            TerminationReason.BudgetExhausted -> "budget-exhausted"
            TerminationReason.Unsupported -> "unsupported"
            else -> "declined"
        }
    }
    frontendRouting = CliRoutingStats(lane, elapsedMs)
    cliLogger(options.verbose, diagnostic, commentPrefix).v {
        "route: $lane in ${elapsedMs}ms" +
            if (presolveAllowanceInitialized) ", routing work ${presolveBudget.spent()}" else ""
    }
}
