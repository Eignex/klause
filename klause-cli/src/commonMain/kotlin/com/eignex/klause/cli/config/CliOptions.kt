package com.eignex.klause.cli.config

import com.eignex.klause.cli.usageError
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.solver.pipeline.FiniteEngine
import com.eignex.klause.solver.pipeline.NODE_LIMIT_KEY

internal const val OPEN_BOUND_PROOF_KEY = "open-bound-proof"
internal const val PRESOLVE_WORK_LIMIT_KEY = "presolve-work-limit"
internal const val LP_PRICING_KEY = "lp-pricing"
internal const val REPRODUCIBLE_KEY = "reproducible"

internal data class MiniZincOptions(
    val oznPath: String? = null,
    val outputObjective: Boolean = false,
    val completeAssignment: Boolean = false,
) {
    val hasAny: Boolean get() = oznPath != null || outputObjective || completeAssignment
}

/**
 * Immutable CLI-level options parsed from command-line arguments.
 * Per-run live state (deadlines, budgets, cancellation tokens, diagnostics) lives in [RunContext].
 */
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
    val semanticOverrides: SemanticOverrides = SemanticOverrides(),
    val sourceOptions: SourceOptions = SourceOptions(),
    val miniZinc: MiniZincOptions = MiniZincOptions(),
) {
    fun resolvedEngine(): FiniteEngine = engine
        ?.let { parseEngine(it) ?: usageError("unknown engine `$it`; expected ${engineIds()}") }
        ?: if (freeSearch) FiniteEngine.BACKTRACK else defaultEngine()

    fun resolveParams(): CliEngineParams = CliEngineParams.parse(engineParams, reproducible)
}

/**
 * CLI-owned `--param` entries parsed once without mutating the raw parameter list.
 * [solverParams] carries only the entries forwarded to the solver pipeline.
 */
internal data class CliEngineParams(
    val openBoundProof: Boolean = true,
    val reproducible: Boolean = false,
    val presolveWorkLimit: AllowanceSetting = AllowanceSetting.Automatic,
    val nodeLimit: AllowanceSetting = AllowanceSetting.Automatic,
    val lpPricing: LpZeroObjectivePricing? = null,
    val solverParams: List<String> = emptyList(),
) {
    companion object {
        fun parse(rawParams: List<String>, reproducibleFlag: Boolean): CliEngineParams {
            val (openBoundProof, afterOpen) = extractBooleanParam(rawParams, OPEN_BOUND_PROOF_KEY, default = true)
            val (presolveWorkLimit, afterPresolve) = extractAllowanceSetting(afterOpen, PRESOLVE_WORK_LIMIT_KEY)
            val (nodeLimit, afterNode) = extractAllowanceSetting(afterPresolve, NODE_LIMIT_KEY)
            val (lpPricing, afterPricing) = extractLpPricingParam(afterNode)
            val reproducibleParam = parseOptionalBooleanParam(afterPricing, REPRODUCIBLE_KEY)
            if (reproducibleFlag && reproducibleParam == false) {
                usageError("--reproducible conflicts with --param $REPRODUCIBLE_KEY=false")
            }
            val effectiveReproducible = reproducibleFlag || reproducibleParam == true
            val solverParams = if (effectiveReproducible && afterPricing.none { it.startsWith("$REPRODUCIBLE_KEY=") }) {
                afterPricing + "$REPRODUCIBLE_KEY=true"
            } else {
                afterPricing
            }
            return CliEngineParams(
                openBoundProof = openBoundProof,
                reproducible = effectiveReproducible,
                presolveWorkLimit = presolveWorkLimit,
                nodeLimit = nodeLimit,
                lpPricing = lpPricing,
                solverParams = solverParams,
            )
        }
    }
}

private fun extractLpPricingParam(params: List<String>): Pair<LpZeroObjectivePricing?, List<String>> {
    val entries = params.filter { it.startsWith("$LP_PRICING_KEY=") }
    if (entries.isEmpty()) return null to params
    val resolved = entries.map { entry ->
        when (val policy = entry.substringAfter('=').lowercase()) {
            "min-bound-support" -> LpZeroObjectivePricing.MIN_BOUND_SUPPORT
            "largest-pivot" -> LpZeroObjectivePricing.LARGEST_PIVOT
            else -> usageError(
                "engine param `$LP_PRICING_KEY` expects min-bound-support | largest-pivot, got `$policy`",
            )
        }
    }.last()
    return resolved to params.filterNot { it.startsWith("$LP_PRICING_KEY=") }
}

private fun parseOptionalBooleanParam(params: List<String>, key: String): Boolean? {
    val entries = params.filter { it.startsWith("$key=") }
    if (entries.isEmpty()) return null
    // Same vocabulary as `EngineParams.bool`, so one spelling does not depend on which side reads the key;
    // the raw token is reported unfolded, since a rejected value is easier to spot as it was typed.
    val values = entries.map { entry ->
        val raw = entry.substringAfter('=')
        when (raw.lowercase()) {
            "true", "on", "1", "yes" -> true
            "false", "off", "0", "no" -> false
            else -> usageError("engine param `$key` expects a boolean, got `$raw`")
        }
    }.distinct()
    return values.singleOrNull()
        ?: usageError("engine param `$key` cannot be set to conflicting values")
}

private fun extractBooleanParam(params: List<String>, key: String, default: Boolean): Pair<Boolean, List<String>> {
    val parsed = parseOptionalBooleanParam(params, key) ?: default
    val remaining = params.filterNot { it.startsWith("$key=") }
    return parsed to remaining
}
