package com.eignex.klause.cli.command

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliHelpSpec
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.MiniZincOptions
import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.config.integerBound
import com.eignex.klause.cli.config.outputFormatIds
import com.eignex.klause.cli.config.parseDurationMillis
import com.eignex.klause.cli.config.parseOutputFormat
import com.eignex.klause.cli.config.realBound
import com.eignex.klause.cli.config.semanticNumber
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.usageError
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.github.ajalt.clikt.completion.CompletionGenerator
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.Context
import com.github.ajalt.clikt.core.subcommands
import com.github.ajalt.clikt.parameters.arguments.argument
import com.github.ajalt.clikt.parameters.groups.OptionGroup
import com.github.ajalt.clikt.parameters.groups.provideDelegate
import com.github.ajalt.clikt.parameters.options.convert
import com.github.ajalt.clikt.parameters.options.flag
import com.github.ajalt.clikt.parameters.options.multiple
import com.github.ajalt.clikt.parameters.options.option
import com.github.ajalt.clikt.parameters.options.versionOption
import com.github.ajalt.clikt.parameters.types.choice

@InternalKlauseApi const val CLI_NAME = "klause"

@InternalKlauseApi
sealed interface CliAction {
    data class Solve(val options: CliOptions) : CliAction
    data class Output(val text: String) : CliAction
}

internal class KlauseRootCommand(
    private val profile: CliProfile,
    onAction: (CliAction) -> Unit,
) : CliktCommand(name = CLI_NAME) {
    init {
        versionOption(profile.identity.version, names = setOf("--version")) { profile.identity.versionLine }
        subcommands(
            listOf(SolveCommand(profile.modes, profile.help(), onAction)) +
                profile.extraSubcommands(onAction) +
                listOf(FormatsCommand(profile.modes, onAction), CompletionsCommand(this, onAction)),
        )
    }

    override fun help(context: Context): String =
        "${profile.identity.versionLine} — constraint, SAT/MaxSAT, MIP, and SMT solver.\n\n" +
            "Invoke directly with a model file (`$CLI_NAME [options] <file>`) as shorthand for `$CLI_NAME solve`. " +
            "Run `$CLI_NAME solve --help` to see all solving flags."

    override fun helpEpilog(context: Context): String = listOf(
        "Examples:", "  $CLI_NAME model.fzn", "  $CLI_NAME -e cp -p 4 -t 30s model.mps",
        "  $CLI_NAME -o json model.fzn", "  $CLI_NAME solve --format dimacs - < instance.cnf",
        "  $CLI_NAME minizinc install", "  $CLI_NAME params lp", "  $CLI_NAME formats",
    ).joinToString("\u0085")

    override fun run() = Unit
}

internal class GeneralOptions : OptionGroup(name = "General options") {
    val allSolutions by option(
        "-a", "--all-solutions",
        help = "Report all solutions (satisfy) or improving incumbents (optimize) (default: off)",
    ).flag(default = false)
    val freeSearch by option(
        "-f", "--free-search", help = "Ignore model search annotations; same as -e cp (default: off)",
    ).flag(default = false)
    val solutionCap by option(
        "-n", "--num-solutions", metavar = "COUNT",
        help = "Stop after reporting COUNT solutions in satisfy mode (default: 1; unlimited with -a)",
    ).convert("COUNT") { it.toLongOrNull() ?: usageError("-n expects an integer, got `$it`") }
    val timeLimitMs by option(
        "-t", "--time-limit", metavar = "DURATION",
        help = "Wall-clock time limit in ms or duration, e.g. 5000, 30s, 2m (default: none)",
    ).convert("DURATION") { parseDurationMillis(it, "-t") }
    val randomSeed by option("-r", "--random-seed", metavar = "SEED", help = "Random seed (default: 0)")
        .convert("SEED") { it.toLongOrNull() ?: usageError("-r expects an integer, got `$it`") }
    val parallel by option(
        "-p", "--parallel", "--parallelism", metavar = "CORES", help = "Solve with CORES parallel lanes (default: 1)",
    ).convert("CORES") { it.toIntOrNull() ?: usageError("-p expects an integer, got `$it`") }
    val nodeLimit by option(
        "--node-limit", metavar = "N", help = "Maximum search nodes (default: unlimited)", hidden = true,
    ).convert("N") {
        it.toLongOrNull()?.takeIf { n -> n > 0 }
            ?: usageError("--node-limit expects a positive integer, got `$it`")
    }
    val statistics by option("-s", "--statistics", help = "Print solving statistics (default: off)").flag()
    val verbose by option("-v", "--verbose", help = "Log progress to stderr (default: off)").flag()
    val debug by option(
        "--debug", help = "Print statistics with lightweight runtime instrumentation (default: off; env: KLAUSE_DEBUG)",
    ).flag()
    val exact by option(
        "--exact", help = "Certify LP deductions exactly; zero source tolerance where applicable (default: off)",
    ).flag()
    val numerical by option(
        "--numerical", help = "Solve a source with real values under the default feasibility tolerance (default: off)",
    ).flag()
    val reproducible by option(
        "--reproducible",
        help = "Schedule presolve, portfolio slices, coverage and companions from charged work " +
            "(single-core; default: off)",
    ).flag()
}

internal class EngineOptions(help: CliHelpSpec) : OptionGroup(name = "Engine and solver options") {
    val engine by option("-e", "--engine", metavar = "NAME", help = help.engineHelp)
    val engineParams by option(
        "--param", metavar = "KEY=VALUE",
        help = "Repeatable solver parameter; run `$CLI_NAME params` to list keys (default: none)",
    ).multiple()
    val tuningOverrides by option("--tune", metavar = "ENGINE.KEY=VALUE", hidden = true).multiple()
    val presolve by option("--presolve", metavar = "STRENGTH", help = help.presolveHelp)
    val lp by option("--lp", metavar = "CEILING", help = help.lpHelp)
}

internal class SourceSemanticOptions : OptionGroup(name = "Source semantics") {
    private fun srcOption(flag: String, help: String, metavar: String = "NUM") =
        option(flag, metavar = metavar, help = "$help (default: format-defined)")

    val linearToleranceEnvelope by option(
        "--source-tolerance-envelope",
        help = "Enable exact LP cuts over an absolute MPS tolerance envelope (default: off)",
    ).flag("--no-source-tolerance-envelope")
    val unboundedIntLo by srcOption("--unbounded-int-lo", "Default lower bound for undeclared integers", "INT|open")
    val unboundedIntHi by srcOption("--unbounded-int-hi", "Default upper bound for undeclared integers", "INT|open")
    val unboundedRealLo by srcOption("--unbounded-real-lo", "Default lower bound for undeclared reals", "NUM|open")
    val unboundedRealHi by srcOption("--unbounded-real-hi", "Default upper bound for undeclared reals", "NUM|open")
    val absoluteTolerance by srcOption("--source-absolute-tolerance", "Absolute source feasibility slack")
    val relativeTolerance by srcOption("--source-relative-tolerance", "Relative source feasibility slack")
    val absoluteOptimalityTolerance by srcOption(
        "--source-absolute-optimality-tolerance", "Absolute source optimality gap",
    )
    val relativeOptimalityTolerance by srcOption(
        "--source-relative-optimality-tolerance", "Relative source optimality gap",
    )
    val infiniteBound by srcOption("--source-infinite-bound", "Least bound magnitude read as infinite")
    val smallCoefficient by srcOption("--source-small-coefficient", "Greatest constraint coefficient read as zero")
    val largeCoefficient by srcOption(
        "--source-large-coefficient", "Least constraint coefficient rejected, or none", "NUM|none",
    )
}

internal class FlatZincOptions : OptionGroup(name = "MiniZinc / FlatZinc options") {
    val oznPath by option(
        "--ozn", metavar = "FILE", help = "MiniZinc output model (.ozn) for solution reconstruction (default: none)",
    )
    val outputObjective by option(
        "--output-objective", help = "Append _objective = <value>; to each FlatZinc solution", hidden = true,
    ).flag(default = false)
    val completeAssignment by option(
        "--output-complete-assignment",
        help = "Include bounded original integer and Boolean coordinates as diagnostic comments", hidden = true,
    ).flag(default = false)
}

internal class SolveCommand(
    modes: List<CliMode>,
    helpSpec: CliHelpSpec,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "solve") {
    val format by option(
        "--format", metavar = "NAME",
        help = "Input format: ${modes.joinToString(" | ") { it.names.first() }} (default: auto-detect)",
    )
    val output by option(
        "-o", "--output", metavar = "FORMAT",
        help = "Output format: ${outputFormatIds()} (aliases: plain, quiet; default: auto)",
    ).convert("FORMAT") { parseOutputFormat(it) }
    val general by GeneralOptions()
    val engine by EngineOptions(helpSpec)
    val source by SourceSemanticOptions()
    val flatZinc by FlatZincOptions()
    val file by argument(name = "FILE", help = "Model file to solve (or `-` for stdin with --format)")

    override fun help(context: Context): String =
        "Solve a model file. Format is detected from the file extension " +
            "(after optional .gz/.zst/.xz/.bz2) unless --format is given."

    override fun helpEpilog(context: Context): String = ENVIRONMENT_HELP_EPILOG

    override fun run() = onAction(
        CliAction.Solve(buildCliOptions(file, format, output ?: OutputFormat.AUTO, general, engine, source, flatZinc)),
    )
}

internal class FormatsCommand(
    private val modes: List<CliMode>,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "formats") {
    override fun help(context: Context): String =
        "List supported input formats, file extensions, and compression suffixes."

    override fun run() {
        val text = buildString {
            appendLine("Supported formats (--format <name>):")
            for (mode in modes) {
                val aliases = mode.names.drop(1).takeIf { it.isNotEmpty() }?.joinToString(", ") ?: "-"
                val exts = mode.extensions.joinToString(", ") { ".$it" }
                appendLine("  ${mode.names.first().padEnd(12)} extensions: ${exts.padEnd(22)} aliases: $aliases")
            }
            append(
                "\nCompression suffixes stripped before extension detection: .gz, .zst, .xz, .bz2\n" +
                    "Stdin: pass `-` as FILE together with `--format <name>` (text formats only).\n\n" +
                    "Output formats (-o / --output <format>):\n" +
                    "  auto         input format's standard protocol (default)\n" +
                    "  json         uniform structured JSON object\n" +
                    "  human        readable terminal output (alias: plain)\n" +
                    "  status       verdict, objective, and optional stats without assignments (alias: quiet)",
            )
        }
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
    override fun run() =
        onAction(CliAction.Output(CompletionGenerator.generateCompletionForCommand(root, shell.lowercase())))
}

private fun buildCliOptions(
    file: String,
    format: String?,
    outputFormat: OutputFormat,
    g: GeneralOptions,
    e: EngineOptions,
    s: SourceSemanticOptions,
    fz: FlatZincOptions,
): CliOptions = CliOptions(
    inputPath = file, formatOverride = format, outputFormat = outputFormat,
    engine = e.engine, freeSearch = g.freeSearch, timeLimitMs = g.timeLimitMs,
    randomSeed = g.randomSeed, parallel = g.parallel, allSolutions = g.allSolutions,
    solutionCap = g.solutionCap, nodeLimit = g.nodeLimit, exact = g.exact,
    numerical = g.numerical, reproducible = g.reproducible, verbose = g.verbose,
    statistics = g.statistics, debug = g.debug, presolve = e.presolve, lp = e.lp,
    engineParams = e.engineParams, tuningOverrides = e.tuningOverrides,
    semanticOverrides = SemanticOverrides(
        undeclaredIntegers = if (s.unboundedIntLo != null || s.unboundedIntHi != null) {
            BoundsOverride(s.unboundedIntLo?.let(::integerBound), s.unboundedIntHi?.let(::integerBound))
        } else null,
        undeclaredReals = if (s.unboundedRealLo != null || s.unboundedRealHi != null) {
            BoundsOverride(s.unboundedRealLo?.let(::realBound), s.unboundedRealHi?.let(::realBound))
        } else null,
    ),
    sourceOptions = SourceOptions(
        linearToleranceEnvelope = s.linearToleranceEnvelope,
        absoluteTolerance = s.absoluteTolerance?.let(::semanticNumber),
        relativeTolerance = s.relativeTolerance?.let(::semanticNumber),
        absoluteOptimalityTolerance = s.absoluteOptimalityTolerance?.let(::semanticNumber),
        relativeOptimalityTolerance = s.relativeOptimalityTolerance?.let(::semanticNumber),
        infiniteBound = s.infiniteBound?.let(::semanticNumber),
        smallCoefficient = s.smallCoefficient?.let(::semanticNumber),
        largeCoefficient = s.largeCoefficient?.takeUnless { it == "none" }?.let(::semanticNumber),
        unlimitedCoefficients = s.largeCoefficient == "none",
    ),
    miniZinc = MiniZincOptions(fz.oznPath, fz.outputObjective, fz.completeAssignment),
)

private const val ENVIRONMENT_HELP_EPILOG =
    "Environment variables (overridden by flags): KLAUSE_ENGINE, KLAUSE_LP, KLAUSE_PORTFOLIO_ARMS, KLAUSE_DEBUG.\n" +
        "Run `$CLI_NAME params` for the full solver parameter and environment knob reference."
