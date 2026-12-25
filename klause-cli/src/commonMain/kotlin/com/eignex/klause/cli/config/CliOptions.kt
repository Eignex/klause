package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptions
import com.eignex.klause.solver.source.NODE_LIMIT_KEY

internal const val OPEN_BOUND_PROOF_KEY = "open-bound-proof"
internal const val PRESOLVE_WORK_LIMIT_KEY = "presolve-work-limit"
internal const val LP_PRICING_KEY = "lp-pricing"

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
        fun parse(
            rawParams: List<String>,
            reproducibleFlag: Boolean,
            tuningOverrides: List<String> = emptyList(),
        ): CliEngineParams {
            val owned = mutableMapOf<String, MutableList<String>>()
            val forwarded = mutableListOf<String>()
            val reproducibleKey = ExecutionOption.reproducible.id
            val preparationKey = ExecutionOption.dryRunPresolve.id
            for (pair in rawParams) {
                val eq = pair.indexOf('=')
                if (eq <= 0) usageError("malformed engine param `$pair`; expected key=value")
                val key = pair.take(eq)
                when (key) {
                    OPEN_BOUND_PROOF_KEY, PRESOLVE_WORK_LIMIT_KEY, NODE_LIMIT_KEY, LP_PRICING_KEY ->
                        owned.getOrPut(key) { mutableListOf() }.add(pair.substring(eq + 1))

                    else -> {
                        if (key == reproducibleKey || key == preparationKey) {
                            owned.getOrPut(key) { mutableListOf() }.add(pair.substring(eq + 1))
                        }
                        forwarded.add(pair)
                    }
                }
            }
            val openBoundProof = booleanSetting(OPEN_BOUND_PROOF_KEY, owned[OPEN_BOUND_PROOF_KEY]) ?: true
            val presolveWork = allowanceSetting(PRESOLVE_WORK_LIMIT_KEY, owned[PRESOLVE_WORK_LIMIT_KEY].orEmpty())
            val nodes = allowanceSetting(NODE_LIMIT_KEY, owned[NODE_LIMIT_KEY].orEmpty())
            val pricing = owned[LP_PRICING_KEY]?.map { lpPricing(it) }?.last()
            val reproducible = booleanSetting(reproducibleKey, owned[reproducibleKey])
            if (reproducibleFlag && reproducible == false) {
                usageError("--reproducible conflicts with --param $reproducibleKey=false")
            }
            if (reproducibleFlag && reproducible == null) forwarded.add("$reproducibleKey=true")
            val prepareOnly = owned[preparationKey]?.last()?.let { booleanValue(preparationKey, it) } ?: false
            return CliEngineParams(openBoundProof, reproducibleFlag || reproducible == true,
                presolveWork, nodes, pricing, prepareOnly, forwarded, tuningOverrides.toList())
        }
    }
}

private fun lpPricing(raw: String): LpZeroObjectivePricing = when (val policy = raw.lowercase()) {
    "min-bound-support" -> LpZeroObjectivePricing.MIN_BOUND_SUPPORT
    "largest-pivot" -> LpZeroObjectivePricing.LARGEST_PIVOT
    else -> usageError("engine param `$LP_PRICING_KEY` expects min-bound-support | largest-pivot, got `$policy`")
}

private fun booleanSetting(key: String, entries: List<String>?): Boolean? {
    if (entries == null) return null
    return entries.map { booleanValue(key, it) }.distinct().singleOrNull()
        ?: usageError("engine param `$key` cannot be set to conflicting values")
}

private fun booleanValue(key: String, raw: String): Boolean = when (raw.lowercase()) {
    "true", "on", "1", "yes" -> true
    "false", "off", "0", "no" -> false
    else -> usageError("engine param `$key` expects a boolean, got `$raw`")
}
