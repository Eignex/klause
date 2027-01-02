package com.eignex.klause.cli.command

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliHelpSpec
import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.defaultEngine
import com.eignex.klause.cli.config.defaultLp
import com.eignex.klause.cli.config.engineIds
import com.eignex.klause.cli.config.params
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.usageError
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptionCategory
import com.eignex.util.runtime.diagnostics.startHeapPeakSampler
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.Context
import com.github.ajalt.clikt.parameters.arguments.argument
import com.github.ajalt.clikt.parameters.arguments.optional
import com.github.ajalt.clikt.parameters.options.option

@InternalKlauseApi
fun solverCliProfile(
    identity: CliIdentity,
    modes: List<CliMode>,
    extraSubcommands: ((CliAction) -> Unit) -> List<CliktCommand> = { emptyList() },
): CliProfile = CliProfile(
    identity = identity,
    modes = modes,
    extraSubcommands = { onAction -> extraSubcommands(onAction) + ParamsCommand(onAction) },
    help = {
        CliHelpSpec(
            engineHelp = "Engine: ${engineIds()}; -f selects ${FiniteEngine.BACKTRACK.shortId} " +
                "(default: ${defaultEngine().id}; env: KLAUSE_ENGINE)",
            presolveHelp = "Presolve strength: ${PresolveEmphasis.ids()}; append +/-<pass> (${PresolvePass.ids()}) " +
                "(default: ${PresolveEmphasis.DEFAULT.id})",
            lpHelp =
            "LP ceiling: ${LpEmphasis.ids()}; append +/-<technique> or preparation=disabled|object|index|admitted " +
                "(default: ${defaultLp() ?: LpEmphasis.AGGRESSIVE.id}; env: KLAUSE_LP)",
        )
    },
    validateEnv = { defaultEngine() },
    beforeSolve = { context ->
        // The sampler cannot see backwards, so it starts before the parse; only for the dry-run diagnostic.
        if (context.params.dryRunPresolve) startHeapPeakSampler()
    },
)

internal class ParamsCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = "params") {
    val category by option(
        "-c",
        "--category",
        metavar = "GROUP",
        help = "Filter by group: ${ExecutionOptionCategory.entries.joinToString(" | ") { it.id }} | env (default: all)",
    )
    val filter by argument(name = "FILTER", help = "Optional case-insensitive substring filter").optional()

    override fun help(context: Context): String =
        "List available `--param key=value` solver parameters with accepted values, defaults, descriptions, " +
            "and environment knobs."

    override fun run() {
        val needle = filter?.lowercase()
        val selectedCategory = category?.lowercase()?.also { raw ->
            val valid = ExecutionOptionCategory.entries.map { it.id } + "env"
            if (raw !in valid) usageError("--category expects ${valid.joinToString(" | ")}, got `$category`")
        }
        fun matches(vararg fields: String): Boolean =
            needle == null || fields.any { needle in it.lowercase() }

        val allParams = ExecutionOption.entries
            .filter { entry ->
                (selectedCategory == null || entry.category.id == selectedCategory) && matches(
                    entry.id, entry.valueType, entry.defaultValue, entry.category.id, entry.description,
                )
            }
            .sortedBy { it.id }

        val envKnobs = if (selectedCategory == null || selectedCategory == "env") {
            buildList {
                add("KLAUSE_ENGINE" to "Default engine (${CliKnobs.engine})")
                add("KLAUSE_LP" to "Default LP ceiling (${CliKnobs.lp})")
                add("KLAUSE_PORTFOLIO_ARMS" to "Default portfolio arm count (${CliKnobs.portfolioArms})")
                add("KLAUSE_DEBUG" to "Enable runtime debug statistics (${CliKnobs.debug})")
                for (propertyKey in KlauseConfig.propertyKeys) {
                    val env = propertyKey.uppercase().replace('.', '_')
                    add(env to "Core config property ($propertyKey)")
                }
            }.filter { (k, v) -> matches(k, v, "env") }
        } else {
            emptyList()
        }

        val text = buildString {
            for (group in ExecutionOptionCategory.entries) {
                val entries = allParams.filter { it.category == group }
                if (entries.isEmpty()) continue
                appendLine("${group.heading} (`--category ${group.id}`):")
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
        onAction(CliAction.Output(text.ifEmpty { emptyHint }))
    }
}
