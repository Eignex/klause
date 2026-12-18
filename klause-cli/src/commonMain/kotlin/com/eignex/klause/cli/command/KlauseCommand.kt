package com.eignex.klause.cli.command

import com.eignex.klause.cli.BuildInfo
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.MiniZincOptions
import com.eignex.klause.cli.config.OPEN_BOUND_PROOF_KEY
import com.eignex.klause.cli.config.PRESOLVE_WORK_LIMIT_KEY
import com.eignex.klause.cli.config.SourceFloatMode
import com.eignex.klause.cli.config.SourceOptions
import com.eignex.klause.cli.config.defaultEngine
import com.eignex.klause.cli.config.defaultLp
import com.eignex.klause.cli.config.engineIds
import com.eignex.klause.cli.config.integerBound
import com.eignex.klause.cli.config.parseDurationMillis
import com.eignex.klause.cli.config.realBound
import com.eignex.klause.cli.config.semanticNumber
import com.eignex.klause.cli.minizinc.MiniZincInstaller
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.usageError
import com.eignex.klause.config.KlauseConfigSchema
import com.eignex.klause.ir.BoundsOverride
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lp.bounding.LpEmphasis
import com.eignex.klause.lp.engine.LpZeroObjectivePricing
import com.eignex.klause.presolve.PresolveEmphasis
import com.eignex.klause.presolve.PresolvePass
import com.eignex.klause.solver.pipeline.ExecutionOption
import com.eignex.klause.solver.pipeline.NODE_LIMIT_KEY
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
import com.github.ajalt.clikt.parameters.options.switch
import com.github.ajalt.clikt.parameters.options.versionOption
import com.github.ajalt.clikt.parameters.types.choice

internal const val CLI_NAME = "klause"

internal sealed interface CliAction {
    data class Solve(val options: CliOptions, val fznProtocol: Boolean) : CliAction
    data class Output(val text: String) : CliAction
}

internal class KlauseRootCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = CLI_NAME) {
    init {
        versionOption(BuildInfo.VERSION, names = setOf("--version")) { BuildInfo.versionLine() }
        subcommands(
            SolveCommand(onAction),
            FznCommand(onAction),
            MinizincCommand(onAction),
            ParamsCommand(onAction),
            FormatsCommand(onAction),
            CompletionsCommand(this, onAction),
        )
    }

    override fun help(context: Context): String =
        "${BuildInfo.versionLine()} — constraint, SAT/MaxSAT, MIP, and SMT solver.\n\n" +
            "Invoke directly with a model file (`$CLI_NAME [options] <file>`) as shorthand for `$CLI_NAME solve`."

    override fun helpEpilog(context: Context): String =
        listOf(
            "Examples:",
            "  $CLI_NAME model.fzn",
            "  $CLI_NAME -e cp -p 4 -t 30s model.mps",
            "  $CLI_NAME solve --format dimacs - < instance.cnf",
            "  $CLI_NAME fzn -a -s model.fzn",
            "  $CLI_NAME minizinc install",
            "  $CLI_NAME params lp",
            "  $CLI_NAME formats",
        ).joinToString("\u0085")

    override fun run() = Unit
}

internal class GeneralOptions : OptionGroup(name = "General options") {
    val allSolutions by option(
        "-a",
        "--all-solutions",
        help = "Report all solutions (satisfy) or improving incumbents (optimize)",
    ).flag(default = false)

    // Improving incumbents always stream on optimize; kept for MiniZinc compatibility.
    val intermediate by option(
        "-i",
        "--intermediate",
        "--intermediate-solutions",
        help = "Print intermediate solutions (optimize)",
    ).flag(default = false)

    val freeSearch by option("-f", "--free-search", help = "Ignore model search annotations (same as -e cp)")
        .flag(default = false)

    val solutionCap by option(
        "-n",
        "--num-solutions",
        metavar = "COUNT",
        help = "Stop after reporting COUNT solutions (satisfy)",
    ).convert("COUNT") { raw -> raw.toLongOrNull() ?: usageError("-n expects an integer, got `$raw`") }

    val timeLimitMs by option(
        "-t",
        "--time-limit",
        metavar = "DURATION",
        help = "Wall-clock time limit in ms or duration (e.g. 5000, 30s, 2m)",
    ).convert("DURATION") { raw -> parseDurationMillis(raw, "-t") }

    val randomSeed by option("-r", "--random-seed", metavar = "SEED", help = "Random seed")
        .convert("SEED") { raw -> raw.toLongOrNull() ?: usageError("-r expects an integer, got `$raw`") }

    val parallel by option("-p", "--parallel", metavar = "CORES", help = "Solve with CORES parallel lanes (default: 1)")
        .convert("CORES") { raw -> raw.toIntOrNull() ?: usageError("-p expects an integer, got `$raw`") }

    val statistics by option("-s", "--statistics", help = "Print solving statistics")
        .flag(default = false)

    val verbose by option("-v", "--verbose", help = "Log progress to stderr")
        .flag(default = false)

    val debug by option(
        "--debug",
        help = "Print statistics with lightweight runtime instrumentation (env: KLAUSE_DEBUG)",
    ).flag(default = false)

    val exact by option(
        "--exact",
        help = "Certify LP deductions exactly; continuous floats and zero source tolerance where applicable",
    ).flag(default = false)

    val reproducible by option(
        "--reproducible",
        help = "Schedule presolve, portfolio slices, coverage and companions from charged work (single-core)",
    ).flag(default = false)
}

internal class EngineOptions : OptionGroup(name = "Engine and solver options") {
    val engine by option(
        "-e",
        "--engine",
        metavar = "NAME",
        help = "Engine: ${engineIds()}; -f selects cp (default: ${defaultEngine().id}; env: KLAUSE_ENGINE)",
    )

    val engineParams by option(
        "--param",
        metavar = "KEY=VALUE",
        help = "Repeatable solver parameter; run `$CLI_NAME params` to list keys",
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

    val lpPricingRaw by option(
        "--lp-pricing",
        metavar = "POLICY",
        help = "Zero-objective LP entering pricing: min-bound-support | largest-pivot (default: min-bound-support)",
    )
}

internal class SourceSemanticOptions : OptionGroup(name = "Source semantics") {
    val linearToleranceEnvelope by option(
        "--source-tolerance-envelope",
        help = "Enable exact LP cuts over an absolute MPS tolerance envelope",
    ).flag("--no-source-tolerance-envelope", default = false)

    val unboundedIntLo by option(
        "--unbounded-int-lo",
        metavar = "INT|open",
        help = "Default lower bound for undeclared integers",
    )
    val unboundedIntHi by option(
        "--unbounded-int-hi",
        metavar = "INT|open",
        help = "Default upper bound for undeclared integers",
    )
    val unboundedRealLo by option(
        "--unbounded-real-lo",
        metavar = "NUM|open",
        help = "Default lower bound for undeclared reals",
    )
    val unboundedRealHi by option(
        "--unbounded-real-hi",
        metavar = "NUM|open",
        help = "Default upper bound for undeclared reals",
    )

    val floatSemantics by option("--float-semantics", metavar = "continuous", help = "Float declaration interpretation")

    val absoluteTolerance by option(
        "--source-absolute-tolerance",
        metavar = "NUM",
        help = "Absolute source feasibility slack",
    )
    val relativeTolerance by option(
        "--source-relative-tolerance",
        metavar = "NUM",
        help = "Relative source feasibility slack",
    )
    val absoluteOptimalityTolerance by option(
        "--source-absolute-optimality-tolerance",
        metavar = "NUM",
        help = "Absolute source optimality gap",
    )
    val relativeOptimalityTolerance by option(
        "--source-relative-optimality-tolerance",
        metavar = "NUM",
        help = "Relative source optimality gap",
    )
    val infiniteBound by option(
        "--source-infinite-bound",
        metavar = "NUM",
        help = "Least bound magnitude read as infinite",
    )
    val smallCoefficient by option(
        "--source-small-coefficient",
        metavar = "NUM",
        help = "Greatest constraint coefficient read as zero",
    )
    val largeCoefficient by option(
        "--source-large-coefficient",
        metavar = "NUM|none",
        help = "Least constraint coefficient rejected, or none",
    )

    val pinAbsentOptionalValues by option(
        help = "Canonicalize absent optional values",
    ).switch(
        "--pin-absent-optional-values" to true,
        "--no-pin-absent-optional-values" to false,
    )
}

internal class FlatZincOptions : OptionGroup(name = "MiniZinc / FlatZinc options") {
    val oznPath by option("--ozn", metavar = "FILE", help = "MiniZinc output model (.ozn) for solution reconstruction")
    val outputObjective by option(
        "--output-objective",
        help = "Append _objective = <value>; to each FlatZinc solution",
        hidden = true,
    ).flag(default = false)
    val completeAssignment by option(
        "--output-complete-assignment",
        help = "Include bounded original integer and Boolean coordinates as diagnostic comments",
    ).flag(default = false)
}

internal class SolveCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = "solve") {
    val format by option(
        "--format",
        "--mode",
        metavar = "NAME",
        help = "Input format: " + MODES.joinToString(" | ") { it.names.first() },
    )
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
        onAction(CliAction.Solve(buildCliOptions(file, format, general, engine, source, flatZinc), fznProtocol = false))
    }
}

internal class FznCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = "fzn") {
    val general by GeneralOptions()
    val engine by EngineOptions()
    val source by SourceSemanticOptions()
    val flatZinc by FlatZincOptions()
    val file by argument(name = "FILE", help = "FlatZinc (.fzn) file to solve (or `-` for stdin)")

    override fun help(context: Context): String =
        "Solve a FlatZinc model under the MiniZinc solver protocol (ignores unknown flags with a stderr note)."

    override fun helpEpilog(context: Context): String = ENVIRONMENT_HELP_EPILOG

    override fun run() {
        val options = buildCliOptions(file, "minizinc", general, engine, source, flatZinc)
        onAction(CliAction.Solve(options, fznProtocol = true))
    }
}

internal class ParamsCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = "params") {
    val filter by argument(name = "FILTER", help = "Optional case-insensitive substring filter").optional()

    override fun help(context: Context): String =
        "List available `--param key=value` solver parameters and environment knobs."

    override fun run() {
        val needle = filter?.lowercase()
        fun matches(vararg fields: String): Boolean =
            needle == null || fields.any { needle in it.lowercase() }

        val cliOwned = listOf(
            OPEN_BOUND_PROOF_KEY to "true|false (CLI routing bound-proof toggle)",
            PRESOLVE_WORK_LIMIT_KEY to "auto|unlimited|<integer> (CLI shared presolve work budget)",
            NODE_LIMIT_KEY to "auto|unlimited|<integer> (CLI shared node allowance)",
        ).filter { (k, v) -> matches(k, v) }

        val solverParams = ExecutionOption.entries
            .filter { it.id != NODE_LIMIT_KEY && matches(it.id, it.valueType) }
            .sortedBy { it.id }

        val envKnobs = buildList {
            add("KLAUSE_ENGINE" to "default engine (${CliKnobs.engine})")
            add("KLAUSE_LP" to "default LP ceiling (${CliKnobs.lp})")
            add("KLAUSE_PORTFOLIO_ARMS" to "default portfolio arm count (${CliKnobs.portfolioArms})")
            add("KLAUSE_DEBUG" to "enable runtime debug statistics (${CliKnobs.debug})")
            add("KLAUSE_PRESOLVE_BUDGET_MS" to "explicit presolve time ceiling in ms (${CliKnobs.presolveBudgetMs})")
            add("KLAUSE_PRESOLVE_BUDGET_FRACTION" to "presolve share of -t (${CliKnobs.presolveBudgetFraction})")
            for (key in KlauseConfigSchema.keys) {
                val env = key.propertyKey.uppercase().replace('.', '_')
                add(env to "core config property (${key.propertyKey})")
            }
        }.filter { (k, v) -> matches(k, v) }

        val text = buildString {
            if (cliOwned.isNotEmpty()) {
                appendLine("CLI allowance and routing parameters (--param key=value):")
                for ((k, v) in cliOwned) appendLine("  ${k.padEnd(36)} $v")
                appendLine()
            }
            if (solverParams.isNotEmpty()) {
                appendLine("Solver parameters (--param key=value):")
                for (opt in solverParams) appendLine("  ${opt.id.padEnd(36)} ${opt.valueType}")
                appendLine()
            }
            if (envKnobs.isNotEmpty()) {
                appendLine("Environment variables (also accepted as JVM system properties):")
                for ((k, v) in envKnobs) appendLine("  ${k.padEnd(36)} $v")
            }
        }.trimEnd()

        onAction(CliAction.Output(text.ifEmpty { "No parameters matching `$filter`." }))
    }
}

internal class FormatsCommand(private val onAction: (CliAction) -> Unit) : CliktCommand(name = "formats") {
    override fun help(context: Context): String =
        "List supported input formats, file extensions, and compression suffixes."

    override fun run() {
        val text = buildString {
            appendLine("Supported formats (--format <name>):")
            for (mode in MODES) {
                val name = mode.names.first()
                val aliases = mode.names.drop(1).takeIf { it.isNotEmpty() }?.joinToString(", ") ?: "-"
                val exts = mode.extensions.joinToString(", ") { ".$it" }
                appendLine("  ${name.padEnd(12)} extensions: ${exts.padEnd(22)} aliases: $aliases")
            }
            appendLine()
            appendLine("Compression suffixes stripped before extension detection: .gz, .zst, .xz, .bz2")
            appendLine("Stdin: pass `-` as FILE together with `--format <name>` (text formats only).")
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

internal class MinizincCommand(onAction: (CliAction) -> Unit) : CliktCommand(name = "minizinc") {
    init {
        subcommands(
            MinizincInstallCommand(onAction),
            MinizincUninstallCommand(onAction),
        )
    }

    override fun help(context: Context): String =
        "Install or remove Klause's MiniZinc solver configuration and predicate library."

    override fun run() = Unit
}

internal class MinizincInstallCommand(
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "install") {
    val dir by option(
        "--dir",
        metavar = "DIR",
        help = "MiniZinc user config directory (default: ~/.minizinc)",
    )
    val executable by option(
        "--executable",
        metavar = "PATH",
        help = "Klause executable path to record in klause.msc (default: detected automatically)",
    )

    override fun help(context: Context): String =
        "Install klause.msc and the embedded predicate library into MiniZinc's user config directory."

    override fun run() {
        val result = MiniZincInstaller.install(dir, executable)
        val text = buildString {
            appendLine("Installed MiniZinc solver configuration:")
            appendLine("  config:     ${result.configPath}")
            appendLine("  library:    ${result.libraryDir} (${result.fileCount} files)")
            appendLine("  executable: ${result.executablePath}")
            appendLine()
            appendLine("Verify with:")
            appendLine("  minizinc --solvers | grep -i klause")
            append("  minizinc --solver klause model.mzn")
        }
        onAction(CliAction.Output(text))
    }
}

internal class MinizincUninstallCommand(
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "uninstall") {
    val dir by option(
        "--dir",
        metavar = "DIR",
        help = "MiniZinc user config directory (default: ~/.minizinc)",
    )

    override fun help(context: Context): String =
        "Remove klause.msc and the installed predicate library from MiniZinc's user config directory."

    override fun run() {
        val result = MiniZincInstaller.uninstall(dir)
        val text = if (!result.removedConfig && !result.removedLibrary) {
            "No Klause MiniZinc installation found at ${result.configPath}."
        } else {
            buildString {
                appendLine("Removed Klause MiniZinc installation:")
                if (result.removedConfig) appendLine("  config:  ${result.configPath}")
                if (result.removedLibrary) appendLine("  library: ${result.libraryDir}")
            }.trimEnd()
        }
        onAction(CliAction.Output(text))
    }
}

private fun buildCliOptions(
    file: String,
    format: String?,
    general: GeneralOptions,
    engine: EngineOptions,
    source: SourceSemanticOptions,
    flatZinc: FlatZincOptions,
): CliOptions {
    val pricingRaw = engine.lpPricingRaw
    val lpPricing = when (val policy = pricingRaw?.lowercase()) {
        null, "min-bound-support" -> LpZeroObjectivePricing.MIN_BOUND_SUPPORT
        "largest-pivot" -> LpZeroObjectivePricing.LARGEST_PIVOT
        else -> usageError("--lp-pricing expects min-bound-support | largest-pivot, got `$policy`")
    }

    val floatMode = source.floatSemantics?.let { raw ->
        when (raw.lowercase()) {
            "continuous" -> SourceFloatMode.CONTINUOUS
            else -> usageError("--float-semantics expects continuous")
        }
    }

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
        engine = engine.engine,
        freeSearch = general.freeSearch,
        timeLimitMs = general.timeLimitMs,
        randomSeed = general.randomSeed,
        parallel = general.parallel,
        allSolutions = general.allSolutions,
        solutionCap = general.solutionCap,
        exact = general.exact,
        reproducible = general.reproducible,
        verbose = general.verbose,
        statistics = general.statistics,
        debug = general.debug,
        presolve = engine.presolve,
        lp = engine.lp,
        lpPricing = lpPricing,
        lpPricingExplicit = pricingRaw != null,
        engineParams = engine.engineParams,
        semanticOverrides = SemanticOverrides(
            undeclaredIntegers = undeclaredInts,
            undeclaredReals = undeclaredReals,
            pinAbsentOptionalValues = source.pinAbsentOptionalValues,
        ),
        sourceOptions = SourceOptions(
            linearToleranceEnvelope = source.linearToleranceEnvelope,
            floatMode = floatMode,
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
