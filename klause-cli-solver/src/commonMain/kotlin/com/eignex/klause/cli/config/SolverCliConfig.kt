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

@InternalKlauseApi fun engineIds(): String = FiniteEngine.entries.joinToString(" | ") { it.id }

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
        private val consumed = setOf(
            ExecutionOption.openBoundProof.id, ExecutionOption.presolveWorkLimit.id, ExecutionOption.nodeLimit.id,
        )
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
                if (key in consumed || key in shared) {
                    owned.getOrPut(key) { mutableListOf() }.add(pair.substring(eq + 1))
                }
                if (key !in consumed) forwarded.add(pair)
            }
            fun bool(opt: ExecutionOption<Boolean>): Boolean? {
                val vals = owned[opt.id].orEmpty().map { opt.read(it) }.distinct()
                if (vals.size > 1) usageError("engine param `${opt.id}` cannot be set to conflicting values")
                return vals.singleOrNull()
            }
            val openBoundProof = bool(ExecutionOption.openBoundProof) ?: true
            val presolveWork = allowanceSetting(
                ExecutionOption.presolveWorkLimit.id, owned, ExecutionOption.presolveWorkLimit::read,
            )
            val nodes = allowanceSetting(ExecutionOption.nodeLimit.id, owned, ExecutionOption.nodeLimit::read)
            val reproducible = bool(ExecutionOption.reproducible)
            val reproducibleKey = ExecutionOption.reproducible.id
            if (reproducibleFlag && reproducible == false) {
                usageError("--reproducible conflicts with --param $reproducibleKey=false")
            }
            if (reproducibleFlag && reproducible == null) forwarded.add("$reproducibleKey=true")
            val prepareOnly = owned[ExecutionOption.dryRunPresolve.id]?.last()
                ?.let(ExecutionOption.dryRunPresolve::read) ?: false
            return CliEngineParams(
                openBoundProof, reproducibleFlag || reproducible == true,
                presolveWork, nodes, prepareOnly, forwarded, tuningOverrides.toList(),
            )
        }
    }
}

internal fun <T> ExecutionOption<T>.read(raw: String): T = try {
    parse(raw)
} catch (failure: PipelineConfigException) {
    usageError(failure.message.orEmpty())
}

internal class SolverRunState(context: RunContext) {
    val params: CliEngineParams = context.options.resolveParams()
    val nodeBudget: NodeBudget? =
        context.nodeBudget ?: (params.nodeLimit as? AllowanceSetting.Remaining)?.let { NodeBudget(it.units) }
    val presolveAllowanceLazy = lazy {
        when (val setting = params.presolveWorkLimit) {
            AllowanceSetting.Automatic -> PresolveBudget()
            AllowanceSetting.Unlimited -> PresolveBudget().apply { enforceTierWorkLimits = false }
            is AllowanceSetting.Remaining -> PresolveBudget(setting.units)
        }
    }
    val routingToken: ExecutionControl by lazy {
        if (!params.openBoundProof) ExecutionControl { true }
        else presolveAllowanceLazy.value.passSlice(ROUTING_WORK_LIMIT, ROUTING_WORK_LIMIT, context.invocationStop)
    }
}

private fun RunContext.solverState(): SolverRunState =
    (backendState as? SolverRunState) ?: SolverRunState(this).also { backendState = it }

@InternalKlauseApi val RunContext.params: CliEngineParams get() = solverState().params

@InternalKlauseApi val RunContext.presolveAllowanceInitialized: Boolean
    get() = solverState().presolveAllowanceLazy.isInitialized()

@InternalKlauseApi val RunContext.presolveBudget: PresolveBudget get() = solverState().presolveAllowanceLazy.value

@InternalKlauseApi val RunContext.effectiveNodeBudget: NodeBudget? get() = solverState().nodeBudget

@InternalKlauseApi fun RunContext.resolvedEngine(): FiniteEngine = options.resolvedEngine()

@InternalKlauseApi fun RunContext.routingCancellation(): ExecutionControl = solverState().routingToken

@InternalKlauseApi
fun RunContext.routingPreparationCancellation(): RoutingPreparationScope = RoutingPreparationScope(
    if (!reproducible && invocationDeadline is ClockDeadline) invocationStop.withBoundedPolling() else invocationStop,
    solverState().routingToken.accounting,
)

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
        reason == TerminationReason.Timeout -> "timeout"
        reason == TerminationReason.Cancelled -> "cancelled"
        reason == TerminationReason.BudgetExhausted -> "budget-exhausted"
        reason == TerminationReason.Unsupported -> "unsupported"
        else -> "declined"
    }
    frontendRouting = CliRoutingStats(lane, elapsedMs)
    cliLogger(options.verbose, diagnostic, commentPrefix).v {
        "route: $lane in ${elapsedMs}ms" +
            if (presolveAllowanceInitialized) ", routing work ${presolveBudget.spent()}" else ""
    }
}
