package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions

internal data class MiniZincOptions(
    val oznPath: String? = null,
    val outputObjective: Boolean = false,
    val completeAssignment: Boolean = false,
) {
    val hasAny: Boolean get() = oznPath != null || outputObjective || completeAssignment
}

// Immutable CLI-level options parsed from command-line arguments.
// Per-run live state (deadlines, budgets, cancellation tokens, diagnostics) lives in `RunContext`.
internal data class CliOptions(
    val inputPath: String? = null,
    val formatOverride: String? = null,
    val outputFormat: OutputFormat = OutputFormat.AUTO,
    val engine: String? = null,
    val freeSearch: Boolean = false,
    val timeLimitMs: Long? = null,
    val randomSeed: Long? = null,
    val parallel: Int? = null,
    val allSolutions: Boolean = false,
    val solutionCap: Long? = null,
    val exact: Boolean = false,
    val reproducible: Boolean = false,
    val verbose: Boolean = false,
    val statistics: Boolean = false,
    val debug: Boolean = false,
    val presolve: String? = null,
    val lp: String? = null,
    val engineParams: List<String> = emptyList(),
    val tuningOverrides: List<String> = emptyList(),
    val semanticOverrides: SemanticOverrides = SemanticOverrides(),
    val sourceOptions: SourceOptions = SourceOptions(),
    val miniZinc: MiniZincOptions = MiniZincOptions(),
) {
    val enumerate: Boolean get() = allSolutions || (solutionCap ?: 1L) > 1L

    fun resolvedEngine(): FiniteEngine = engine
        ?.let { parseEngine(it) ?: usageError("unknown engine `$it`; expected ${engineIds()}") }
        ?: if (freeSearch) FiniteEngine.BACKTRACK else defaultEngine()

    fun resolveParams(): CliEngineParams = CliEngineParams.parse(engineParams, reproducible, tuningOverrides)
}

internal class CliEngineParams private constructor(
    val openBoundProof: Boolean,
    val reproducible: Boolean,
    val presolveWorkLimit: AllowanceSetting,
    val nodeLimit: AllowanceSetting,
    val lpPricing: LpZeroObjectivePricing?,
    val dryRunPresolve: Boolean,
    val solverParams: List<String>,
    val tuningOverrides: List<String>,
) {
    val executionOptions = ExecutionOptions.parse(solverParams).withTuning(tuningOverrides)

    companion object {
        // Read here and not forwarded: the CLI turns each into a budget or a request field of its own.
        private val consumed = setOf(
            ExecutionOption.openBoundProof.id, ExecutionOption.presolveWorkLimit.id,
            ExecutionOption.nodeLimit.id, ExecutionOption.lpPricing.id,
        )

        // Read here and forwarded as well.
        private val shared = setOf(ExecutionOption.reproducible.id, ExecutionOption.dryRunPresolve.id)

        fun parse(
            rawParams: List<String>,
            reproducibleFlag: Boolean,
            tuningOverrides: List<String> = emptyList(),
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
            val openBoundProof = booleanSetting(ExecutionOption.openBoundProof, owned) ?: true
            val presolveWork = allowanceSetting(ExecutionOption.presolveWorkLimit, owned)
            val nodes = allowanceSetting(ExecutionOption.nodeLimit, owned)
            val pricing = owned[ExecutionOption.lpPricing.id]?.map { ExecutionOption.lpPricing.read(it) }?.last()
            val reproducible = booleanSetting(ExecutionOption.reproducible, owned)
            val reproducibleKey = ExecutionOption.reproducible.id
            if (reproducibleFlag && reproducible == false) {
                usageError("--reproducible conflicts with --param $reproducibleKey=false")
            }
            if (reproducibleFlag && reproducible == null) forwarded.add("$reproducibleKey=true")
            val preparation = ExecutionOption.dryRunPresolve
            val prepareOnly = owned[preparation.id]?.last()?.let { preparation.read(it) } ?: false
            return CliEngineParams(openBoundProof, reproducibleFlag || reproducible == true,
                presolveWork, nodes, pricing, prepareOnly, forwarded, tuningOverrides.toList())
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
