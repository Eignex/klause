package com.eignex.klause.cli.command

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.MiniZincOptions
import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.config.defaultEngine
import com.eignex.klause.cli.config.defaultLp
import com.eignex.klause.cli.config.engineIds
import com.eignex.klause.cli.config.integerBound
import com.eignex.klause.cli.config.outputFormatIds
import com.eignex.klause.cli.config.parseDurationMillis
import com.eignex.klause.cli.config.parseOutputFormat
import com.eignex.klause.cli.config.realBound
import com.eignex.klause.cli.config.semanticNumber
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.usageError
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.source.ExecutionOption
import com.eignex.klause.solver.source.ExecutionOptionCategory
import com.github.ajalt.clikt.completion.CompletionGenerator
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.Context
import com.github.ajalt.clikt.core.subcommands
import com.github.ajalt.clikt.parameters.arguments.argument
import com.github.ajalt.clikt.parameters.arguments.optional
import com.github.ajalt.clikt.parameters.groups.OptionGroup
import com.github.ajalt.clikt.parameters.groups.provideDelegate
import com.github.ajalt.clikt.parameters.options.convert
import com.github.ajalt.clikt.parameters.options.flag
import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.versionOption
import com.github.ajalt.clikt.parameters.types.choice

@InternalKlauseApi
const val CLI_NAME = "klause"

@InternalKlauseApi
sealed interface CliAction {
    @InternalKlauseApi
    data class Solve(val options: CliOptions) : CliAction

    @InternalKlauseApi
    data class Output(val text: String) : CliAction
}

@InternalKlauseApi
class KlauseRootCommand(
    private val profile: CliProfile,
    onAction: (CliAction) -> Unit,
) : CliktCommand(name = CLI_NAME) {
    init {
        versionOption(profile.identity.version, names = setOf("--version")) { profile.identity.versionLine }
        subcommands(
            listOf(
                SolveCommand(profile.modes, onAction),
            ) + profile.extraSubcommands(onAction) + listOf(
                ParamsCommand(onAction),
                FormatsCommand(profile.modes, onAction),
                CompletionsCommand(this, onAction),
            ),
        )
    }

    override fun help(context: Context): String =
        "${profile.identity.versionLine} — constraint, SAT/MaxSAT, MIP, and SMT solver.\n\n" +
            "Invoke directly with a model file (`$CLI_NAME [options] <file>`) as shorthand for `$CLI_NAME solve`. " +
            "Run `$CLI_NAME solve --help` to see all solving flags."

    override fun helpEpilog(context: Context): String =
        listOf(
            "Examples:",
            "  $CLI_NAME model.fzn",
            "  $CLI_NAME -e cp -p 4 -t 30s model.mps",
            "  $CLI_NAME -o json model.fzn",
            "  $CLI_NAME solve --format dimacs - < instance.cnf",
            "  $CLI_NAME minizinc install",
            "  $CLI_NAME params lp",
            "  $CLI_NAME formats",
        ).joinToString("\u0085")

    override fun run() = Unit
}

@InternalKlauseApi
class GeneralOptions : OptionGroup(name = "General options") {
    val allSolutions by option(
        "-a",
        "--all-solutions",
        help = "Report all solutions (satisfy) or improving incumbents (optimize) (default: off)",
    ).flag(default = false)

    val freeSearch by option(
        "-f",
        "--free-search",
        help = "Ignore model search annotations; same as -e ${FiniteEngine.BACKTRACK.shortId} (default: off)",
    ).flag(default = false)

    val solutionCap by option(
        "-n",
        "--num-solutions",
        metavar = "COUNT",
        help = "Stop after reporting COUNT solutions in satisfy mode (default: 1; unlimited with -a)",
    ).convert("COUNT") { raw -> raw.toLongOrNull() ?: usageError("-n expects an integer, got `$raw`") }

    val timeLimitMs by option(
        "-t",
        "--time-limit",
        metavar = "DURATION",
        help = "Wall-clock time limit in ms or duration, e.g. 5000, 30s, 2m (default: none)",
    ).convert("DURATION") { raw -> parseDurationMillis(raw, "-t") }

    val randomSeed by option("-r", "--random-seed", metavar = "SEED", help = "Random seed (default: 0)")
        .convert("SEED") { raw -> raw.toLongOrNull() ?: usageError("-r expects an integer, got `$raw`") }

    val parallel by option("-p", "--parallel", metavar = "CORES", help = "Solve with CORES parallel lanes (default: 1)")
        .convert("CORES") { raw -> raw.toIntOrNull() ?: usageError("-p expects an integer, got `$raw`") }

    val statistics by option("-s", "--statistics", help = "Print solving statistics (default: off)")
        .flag(default = false)

    val verbose by option("-v", "--verbose", help = "Log progress to stderr (default: off)")
        .flag(default = false)

    val debug by option(
        "--debug",
        help = "Print statistics with lightweight runtime instrumentation (default: off; env: KLAUSE_DEBUG)",
    ).flag(default = false)

    val exact by option(
        "--exact",
        help = "Certify LP deductions exactly; zero source tolerance where applicable (default: off)",
    ).flag(default = false)

    val numerical by option(
        "--numerical",
        help = "Solve a source with real values under the default feasibility tolerance (default: off)",
    ).flag(default = false)

    val reproducible by option(
        "--reproducible",
        help = "Schedule presolve, portfolio slices, coverage and companions from charged work " +
            "(single-core; default: off)",
    ).flag(default = false)
}

@InternalKlauseApi
class EngineOptions : OptionGroup(name = "Engine and solver options") {
    val engine by option(
        "-e",
        "--engine",
        metavar = "NAME",
        help = "Engine: ${engineIds()}; -f selects ${FiniteEngine.BACKTRACK.shortId} " +
            "(default: ${defaultEngine().id}; env: KLAUSE_ENGINE)",
    )

    val engineParams by option(
        "--param",
        metavar = "KEY=VALUE",
        help = "Repeatable solver parameter; run `$CLI_NAME params` to list keys (default: none)",
    ).multiple()

    val tuningOverrides by option(
        "--tune",
        metavar = "ENGINE.KEY=VALUE",
        hidden = true,
    ).multiple()

    val presolve by option(
        "--presolve",
        metavar = "STRENGTH",
        help = "Presolve strength: ${PresolveEmphasis.ids()}; append +/-<pass> (${PresolvePass.ids()}) " +
            "(default: ${PresolveEmphasis.DEFAULT.id})",
    )

    val lp by option(
        "--lp",
        metavar = "CEILING",
        help = "LP ceiling: ${LpEmphasis.ids()}; append +/-<technique> or preparation=disabled|object|index|admitted " +
            "(default: ${defaultLp() ?: LpEmphasis.AGGRESSIVE.id}; env: KLAUSE_LP)",
    )
}

@InternalKlauseApi
class SourceSemanticOptions : OptionGroup(name = "Source semantics") {
    val linearToleranceEnvelope by option(
        "--source-tolerance-envelope",
        help = "Enable exact LP cuts over an absolute MPS tolerance envelope (default: off)",
    ).flag("--no-source-tolerance-envelope", default = false)

    val unboundedIntLo by option(
        "--unbounded-int-lo",
        metavar = "INT|open",
        help = "Default lower bound for undeclared integers (default: format-defined)",
    )
    val unboundedIntHi by option(
        "--unbounded-int-hi",
        metavar = "INT|open",
        help = "Default upper bound for undeclared integers (default: format-defined)",
    )
    val unboundedRealLo by option(
        "--unbounded-real-lo",
        metavar = "NUM|open",
        help = "Default lower bound for undeclared reals (default: format-defined)",
    )
    val unboundedRealHi by option(
        "--unbounded-real-hi",
        metavar = "NUM|open",
        help = "Default upper bound for undeclared reals (default: format-defined)",
    )

    val absoluteTolerance by option(
        "--source-absolute-tolerance",
        metavar = "NUM",
        help = "Absolute source feasibility slack (default: format-defined)",
    )
    val relativeTolerance by option(
        "--source-relative-tolerance",
        metavar = "NUM",
        help = "Relative source feasibility slack (default: format-defined)",
    )
    val absoluteOptimalityTolerance by option(
        "--source-absolute-optimality-tolerance",
        metavar = "NUM",
        help = "Absolute source optimality gap (default: format-defined)",
    )
    val relativeOptimalityTolerance by option(
        "--source-relative-optimality-tolerance",
        metavar = "NUM",
        help = "Relative source optimality gap (default: format-defined)",
    )
    val infiniteBound by option(
        "--source-infinite-bound",
        metavar = "NUM",
        help = "Least bound magnitude read as infinite (default: format-defined)",
    )
    val smallCoefficient by option(
        "--source-small-coefficient",
        metavar = "NUM",
        help = "Greatest constraint coefficient read as zero (default: format-defined)",
    )
    val largeCoefficient by option(
        "--source-large-coefficient",
        metavar = "NUM|none",
        help = "Least constraint coefficient rejected, or none (default: format-defined)",
    )
}

@InternalKlauseApi
class FlatZincOptions : OptionGroup(name = "MiniZinc / FlatZinc options") {
    val oznPath by option(
        "--ozn",
        metavar = "FILE",
        help = "MiniZinc output model (.ozn) for solution reconstruction (default: none)",
    )
    val outputObjective by option(
        "--output-objective",
        help = "Append _objective = <value>; to each FlatZinc solution",
        hidden = true,
    ).flag(default = false)
    val completeAssignment by option(
        "--output-complete-assignment",
        help = "Include bounded original integer and Boolean coordinates as diagnostic comments",
        hidden = true,
    ).flag(default = false)
}

@InternalKlauseApi
class SolveCommand(
    modes: List<CliMode>,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "solve") {
    val format by option(
        "--format",
        metavar = "NAME",
        help = "Input format: ${modes.joinToString(" | ") { it.names.first() }} (default: auto-detect)",
    )
    val output by option(
        "-o",
        "--output",
        metavar = "FORMAT",
        help = "Output format: ${outputFormatIds()} (aliases: plain, quiet; default: auto)",
    ).convert("FORMAT") { raw -> parseOutputFormat(raw) }
    val general by GeneralOptions()
    val engine by EngineOptions()
    val source by SourceSemanticOptions()
    val flatZinc by FlatZincOptions()
    val file by argument(name = "FILE", help = "Model file to solve (or `-` for stdin with --format)")

    override fun help(context: Context): String =
        "Solve a model file. Format is detected from the file extension " +
            "(after optional .gz/.zst/.xz/.bz2) unless --format is given."

    override fun helpEpilog(context: Context): String = ENVIRONMENT_HELP_EPILOG

    override fun run() {
        val options = buildCliOptions(file, format, output ?: OutputFormat.AUTO, general, engine, source, flatZinc)
        onAction(CliAction.Solve(options))
    }
}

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
                add(
                    "KLAUSE_PRESOLVE_BUDGET_MS" to
                        "Explicit presolve time ceiling in ms (${CliKnobs.presolveBudgetMs})",
                )
                add(
                    "KLAUSE_PRESOLVE_BUDGET_FRACTION" to
                        "Presolve share of -t (${CliKnobs.presolveBudgetFraction})",
                )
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

@InternalKlauseApi
class FormatsCommand(
    private val modes: List<CliMode>,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "formats") {
    override fun help(context: Context): String =
        "List supported input formats, file extensions, and compression suffixes."

    override fun run() {
        val text = buildString {
            appendLine("Supported formats (--format <name>):")
            for (mode in modes) {
                val name = mode.names.first()
                val aliases = mode.names.drop(1).takeIf { it.isNotEmpty() }?.joinToString(", ") ?: "-"
                val exts = mode.extensions.joinToString(", ") { ".$it" }
                appendLine("  ${name.padEnd(12)} extensions: ${exts.padEnd(22)} aliases: $aliases")
            }
            appendLine()
            appendLine("Compression suffixes stripped before extension detection: .gz, .zst, .xz, .bz2")
            appendLine("Stdin: pass `-` as FILE together with `--format <name>` (text formats only).")
            appendLine()
            appendLine("Output formats (-o / --output <format>):")
            appendLine("  auto         input format's standard protocol (default)")
            appendLine("  json         uniform structured JSON object")
            appendLine("  human        readable terminal output (alias: plain)")
            appendLine("  status       verdict, objective, and optional stats without assignments (alias: quiet)")
        }.trimEnd()
        onAction(CliAction.Output(text))
    }
}

internal class CompletionsCommand(
    private val root: CliktCommand,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "completions") {
    val shell by argument(name = "SHELL", help = "Target shell: bash | zsh | fish")
        .choice("bash", "zsh", "fish", ignoreCase = true)

    override fun help(context: Context): String = "Generate a shell completion script."

    override fun run() {
        onAction(CliAction.Output(CompletionGenerator.generateCompletionForCommand(root, shell.lowercase())))
    }
}

private fun buildCliOptions(
    file: String,
    format: String?,
    outputFormat: OutputFormat,
    general: GeneralOptions,
    engine: EngineOptions,
    source: SourceSemanticOptions,
    flatZinc: FlatZincOptions,
): CliOptions {
    val undeclaredInts = if (source.unboundedIntLo != null || source.unboundedIntHi != null) {
        BoundsOverride(
            lower = source.unboundedIntLo?.let(::integerBound),
            upper = source.unboundedIntHi?.let(::integerBound),
        )
    } else null

    val undeclaredReals = if (source.unboundedRealLo != null || source.unboundedRealHi != null) {
        BoundsOverride(
            lower = source.unboundedRealLo?.let(::realBound),
            upper = source.unboundedRealHi?.let(::realBound),
        )
    } else null

    val unlimitedCoefficients = source.largeCoefficient == "none"
    val largeCoefficient = source.largeCoefficient?.takeUnless { it == "none" }?.let(::semanticNumber)

    return CliOptions(
        inputPath = file,
        formatOverride = format,
        outputFormat = outputFormat,
        engine = engine.engine,
        freeSearch = general.freeSearch,
        timeLimitMs = general.timeLimitMs,
        randomSeed = general.randomSeed,
        parallel = general.parallel,
        allSolutions = general.allSolutions,
        solutionCap = general.solutionCap,
        exact = general.exact,
        numerical = general.numerical,
        reproducible = general.reproducible,
        verbose = general.verbose,
        statistics = general.statistics,
        debug = general.debug,
        presolve = engine.presolve,
        lp = engine.lp,
        engineParams = engine.engineParams,
        tuningOverrides = engine.tuningOverrides,
        semanticOverrides = SemanticOverrides(
            undeclaredIntegers = undeclaredInts,
            undeclaredReals = undeclaredReals,
        ),
        sourceOptions = SourceOptions(
            linearToleranceEnvelope = source.linearToleranceEnvelope,
            absoluteTolerance = source.absoluteTolerance?.let(::semanticNumber),
            relativeTolerance = source.relativeTolerance?.let(::semanticNumber),
            absoluteOptimalityTolerance = source.absoluteOptimalityTolerance?.let(::semanticNumber),
            relativeOptimalityTolerance = source.relativeOptimalityTolerance?.let(::semanticNumber),
            infiniteBound = source.infiniteBound?.let(::semanticNumber),
            smallCoefficient = source.smallCoefficient?.let(::semanticNumber),
            largeCoefficient = largeCoefficient,
            unlimitedCoefficients = unlimitedCoefficients,
        ),
        miniZinc = MiniZincOptions(
            oznPath = flatZinc.oznPath,
            outputObjective = flatZinc.outputObjective,
            completeAssignment = flatZinc.completeAssignment,
        ),
    )
}

private const val ENVIRONMENT_HELP_EPILOG =
    "Environment variables (overridden by flags): KLAUSE_ENGINE, KLAUSE_LP, KLAUSE_PORTFOLIO_ARMS, " +
        "KLAUSE_DEBUG, KLAUSE_PRESOLVE_BUDGET_MS, KLAUSE_PRESOLVE_BUDGET_FRACTION.\n" +
        "Run `$CLI_NAME params` for the full solver parameter and environment knob reference."
