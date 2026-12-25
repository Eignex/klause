@file:Suppress("MaxLineLength", "MaximumLineLength", "LongMethod", "CyclomaticComplexMethod", "MultilineLoop")

package com.eignex.klause.cli

import com.eignex.klause.cli.config.AllowanceSetting
import com.eignex.klause.cli.config.CliEngineParams
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.config.KlauseConfigSchema
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.NODE_LIMIT_KEY
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

// Throwaway: the former CLI parsing and parameter listing, kept verbatim, against the registry's.
class CallerParametersComparisonTest {
    private fun former(params: List<String>, flag: Boolean): String = outcome {
        val r = OldParams.parse(params, flag)
        listOf(r.openBoundProof, r.reproducible, r.presolveWorkLimit, r.nodeLimit, r.lpPricing, r.dryRunPresolve, r.solverParams)
    }

    private fun current(params: List<String>, flag: Boolean): String = outcome {
        val r: CliEngineParams = CliOptions(engineParams = params, reproducible = flag).resolveParams()
        listOf(r.openBoundProof, r.reproducible, r.presolveWorkLimit, r.nodeLimit, r.lpPricing, r.dryRunPresolve, r.solverParams)
    }

    private fun outcome(run: () -> List<Any?>): String = try {
        run().toString()
    } catch (failure: RuntimeException) {
        "${failure::class.simpleName}: ${failure.message}"
    }

    private val keys = listOf("open-bound-proof", "presolve-work-limit", "lp-pricing", "node-limit", "reproducible", "dry-run-presolve")
    private val texts = listOf(
        "true", "FALSE", "on", "off", "1", "0", "yes", "no", "auto", "AUTO", "unlimited", "Unlimited", "7", "007", "-1", "1.5",
        "min-bound-support", "Largest-Pivot", "bad", "BAD", "", " 5", "99999999999999999999", "a=b",
    )

    @Test
    fun `single and repeated settings should resolve as before`() {
        var compared = 0
        val failures = mutableListOf<String>()
        fun compare(params: List<String>) {
            for (flag in listOf(false, true)) {
                compared++
                val old = former(params, flag)
                val new = current(params, flag)
                if (old != new) failures += "$params $flag\n  old $old\n  new $new"
            }
        }
        compare(emptyList())
        compare(listOf("seed=3", "=1", "x"))
        compare(listOf("noequals"))
        compare(listOf("not-a-key=1", "presolve-work-limits=3"))
        for (key in keys) for (first in texts) {
            compare(listOf("$key=$first"))
            for (second in texts) compare(listOf("$key=$first", "seed=2", "$key=$second"))
        }
        for (a in keys) for (b in keys) if (a != b) for (x in texts) for (y in listOf("bad", "0", "true", "auto")) compare(listOf("$a=$x", "$b=$y"))
        println("COMPARED $compared parameter lists")
        assertTrue(failures.isEmpty(), failures.take(20).joinToString("\n"))
    }

    @Test
    fun `the parameter listing should be byte identical`() {
        val categories = listOf(null, "general", "presolve", "portfolio", "backtrack", "lp", "local-search", "arithmetic", "env", "LP")
        val filters = listOf(null, "luby", "lp-pricing", "work", "auto", "general", "zero-objective", "zzz")
        var compared = 0
        for (category in categories) for (filter in filters) {
            val args = listOfNotNull("params", category?.let { "--category" }, category, filter).toTypedArray()
            assertEquals(formerListing(category, filter) + System.lineSeparator(), acceptedCli(*args), "$category $filter")
            compared++
        }
        println("COMPARED $compared listings")
        assertEquals(118, ExecutionOption.entries.size)
    }

    @Test
    fun `the category help and error should be unchanged`() {
        val ids = "general | presolve | portfolio | backtrack | lp | local-search | arithmetic | env"
        assertTrue("--category expects $ids, got `bogus`" in refusedCli("params", "--category", "bogus"))
        val help = acceptedCli("params", "--help").replace(Regex("\\s+"), " ")
        assertTrue("Filter by group: $ids (default: all)" in help, help)
    }
}

private fun formerListing(category: String?, filter: String?): String {
    val needle = filter?.lowercase()
    val selectedCategory = category?.lowercase()
    fun matches(vararg fields: String): Boolean =
        needle == null || fields.any { needle in it.lowercase() }

    val cliExtra = listOf(
        ParamDoc(
            "open-bound-proof",
            "true|false",
            "true",
            "general",
            "Include open-model bound-proof routing when proving optimality.",
        ),
        ParamDoc(
            "presolve-work-limit",
            "auto|unlimited|<integer>",
            "auto",
            "presolve",
            "Shared presolve work allowance.",
        ),
        ParamDoc(
            "lp-pricing",
            "min-bound-support|largest-pivot",
            "min-bound-support",
            "lp",
            "Zero-objective LP entering variable pricing policy.",
        ),
    )
    val solverDocs = ExecutionOption.entries.filter { opt -> cliExtra.none { it.id == opt.id } }.map { opt ->
        ParamDoc(opt.id, opt.valueType, opt.defaultValue, opt.category.id, opt.description)
    }
    val allParams = (cliExtra + solverDocs)
        .filter { doc ->
            (selectedCategory == null || doc.category == selectedCategory) &&
                matches(doc.id, doc.valueType, doc.defaultValue, doc.category, doc.description)
        }
        .sortedBy { it.id }

    val envKnobs = if (selectedCategory == null || selectedCategory == "env") {
        buildList {
            add("KLAUSE_ENGINE" to "Default engine (${CliKnobs.engine})")
            add("KLAUSE_LP" to "Default LP ceiling (${CliKnobs.lp})")
            add("KLAUSE_PORTFOLIO_ARMS" to "Default portfolio arm count (${CliKnobs.portfolioArms})")
            add("KLAUSE_DEBUG" to "Enable runtime debug statistics (${CliKnobs.debug})")
            add(
                "KLAUSE_PRESOLVE_BUDGET_MS" to
                    "Explicit presolve time ceiling in ms (${CliKnobs.presolveBudgetMs})",
            )
            add(
                "KLAUSE_PRESOLVE_BUDGET_FRACTION" to
                    "Presolve share of -t (${CliKnobs.presolveBudgetFraction})",
            )
            for (key in KlauseConfigSchema.keys) {
                val env = key.propertyKey.uppercase().replace('.', '_')
                add(env to "Core config property (${key.propertyKey})")
            }
        }.filter { (k, v) -> matches(k, v, "env") }
    } else {
        emptyList()
    }

    val text = buildString {
        for ((catId, heading) in PARAM_CATEGORIES) {
            val entries = allParams.filter { it.category == catId }
            if (entries.isEmpty()) continue
            appendLine("$heading (`--category $catId`):")
            for (entry in entries) {
                appendLine("  ${entry.id.padEnd(36)} ${entry.valueType}  (default: ${entry.defaultValue})")
                appendLine("    ${entry.description}")
            }
            appendLine()
        }
        if (envKnobs.isNotEmpty()) {
            appendLine("Environment variables (also accepted as JVM system properties; `--category env`):")
            for ((k, v) in envKnobs) appendLine("  ${k.padEnd(36)} $v")
        }
    }.trimEnd()

    val emptyHint = when {
        filter != null && category != null -> "No parameters matching `$filter` in category `$category`."
        filter != null -> "No parameters matching `$filter`."
        else -> "No parameters in category `$category`."
    }
    return text.ifEmpty { emptyHint }
}

private data class ParamDoc(
    val id: String,
    val valueType: String,
    val defaultValue: String,
    val category: String,
    val description: String,
)

private val PARAM_CATEGORIES = listOf(
    "general" to "General & allowances",
    "presolve" to "Presolve",
    "portfolio" to "Portfolio & parallelism",
    "backtrack" to "Backtrack / CP-SAT",
    "lp" to "LP relaxation & source LP",
    "local-search" to "Local search & ALNS",
    "arithmetic" to "Open & nonlinear arithmetic",
)

private const val OPEN_BOUND_PROOF_KEY = "open-bound-proof"
private const val PRESOLVE_WORK_LIMIT_KEY = "presolve-work-limit"
private const val LP_PRICING_KEY = "lp-pricing"

private class OldParams private constructor(
    val openBoundProof: Boolean,
    val reproducible: Boolean,
    val presolveWorkLimit: AllowanceSetting,
    val nodeLimit: AllowanceSetting,
    val lpPricing: LpZeroObjectivePricing?,
    val dryRunPresolve: Boolean,
    val solverParams: List<String>,
) {

    companion object {
        fun parse(rawParams: List<String>, reproducibleFlag: Boolean): OldParams {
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
            val presolveWork = oldAllowance(PRESOLVE_WORK_LIMIT_KEY, owned[PRESOLVE_WORK_LIMIT_KEY].orEmpty())
            val nodes = oldAllowance(NODE_LIMIT_KEY, owned[NODE_LIMIT_KEY].orEmpty())
            val pricing = owned[LP_PRICING_KEY]?.map { lpPricing(it) }?.last()
            val reproducible = booleanSetting(reproducibleKey, owned[reproducibleKey])
            if (reproducibleFlag && reproducible == false) {
                usageError("--reproducible conflicts with --param $reproducibleKey=false")
            }
            if (reproducibleFlag && reproducible == null) forwarded.add("$reproducibleKey=true")
            val prepareOnly = owned[preparationKey]?.last()?.let { booleanValue(preparationKey, it) } ?: false
            return OldParams(openBoundProof, reproducibleFlag || reproducible == true,
                presolveWork, nodes, pricing, prepareOnly, forwarded)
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

private fun oldAllowance(key: String, entries: List<String>): AllowanceSetting {
    val settings = entries.map { raw ->
        when (raw.lowercase()) {
            "auto" -> AllowanceSetting.Automatic
            "unlimited" -> AllowanceSetting.Unlimited
            else -> {
                val units = raw.toLongOrNull()
                if (units == null || units < 0L) {
                    usageError("engine param `$key` expects auto, unlimited or a non-negative integer, got `$raw`")
                }
                AllowanceSetting.Remaining(units)
            }
        }
    }.distinct()
    if (settings.size > 1) usageError("engine param `$key` cannot be set to conflicting values")
    return settings.singleOrNull() ?: AllowanceSetting.Automatic
}
