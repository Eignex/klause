package com.eignex.klause.cli

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.command.CLI_NAME
import com.eignex.klause.cli.command.CliAction
import com.eignex.klause.cli.command.parseCliCommand
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.output.StructuredOutput
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.config.PipelineConfigException
import com.eignex.klause.formats.FormatException
import com.eignex.klause.result.UnsoundnessException
import com.eignex.util.process.exitProcess
import com.eignex.util.process.printErrorLine
import com.eignex.util.process.processProperty
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.PrintHelpMessage
import com.github.ajalt.clikt.core.PrintMessage
import com.github.ajalt.clikt.core.UsageError

@InternalKlauseApi
data class CliIdentity(
    val id: String,
    val name: String,
    val version: String,
    val versionLine: String,
) {
    @InternalKlauseApi
    companion object {
        val DEFAULT: CliIdentity = CliIdentity("com.eignex.klause", "Klause", "0.0.1", "Klause 0.0.1")
    }
}

@InternalKlauseApi
data class CliHelpSpec(
    val engineHelp: String = "Engine: cp | ls | portfolio (default: cp; env: KLAUSE_ENGINE)",
    val presolveHelp: String = "Presolve strength (default: auto)",
    val lpHelp: String = "LP ceiling (default: auto; env: KLAUSE_LP)",
)

@InternalKlauseApi
data class CliProfile(
    val identity: CliIdentity,
    val modes: List<CliMode>,
    val extraSubcommands: ((CliAction) -> Unit) -> List<CliktCommand> = { emptyList() },
    val help: () -> CliHelpSpec = { CliHelpSpec() },
    val validateEnv: () -> Unit = {},
    val beforeSolve: (RunContext) -> Unit = {},
)

// A verdict the solver itself refuted gets its own code so no harness mistakes it for a bad input.
private const val EXIT_OK = 0
private const val EXIT_ERROR = 2
private const val EXIT_UNSOUND = 3

@InternalKlauseApi
fun runCliMain(args: Array<String>, profile: CliProfile) {
    val code = runCli(args, profile)
    if (code != EXIT_OK) exitProcess(code)
}

// Returns the exit code instead of exiting, so the error boundary is testable.
@InternalKlauseApi
fun runCli(args: Array<String>, profile: CliProfile): Int = try {
    if (args.singleOrNull() == "--version") println(profile.identity.versionLine) else run(args, profile)
    EXIT_OK
} catch (e: PrintHelpMessage) {
    finish(e.context?.command?.getFormattedHelp(e).orEmpty(), succeeded = e.statusCode == 0 && args.isNotEmpty())
} catch (e: PrintMessage) {
    finish(e.message.orEmpty(), succeeded = e.statusCode == 0)
} catch (e: UsageError) {
    finish(e.context?.command?.getFormattedHelp(e) ?: "$CLI_NAME: ${e.message.orEmpty()}")
} catch (e: CliktError) {
    finish("$CLI_NAME: ${e.message.orEmpty()}")
} catch (e: CliUsageException) {
    finish("$CLI_NAME: ${e.message}")
} catch (e: CliIoException) {
    finish("$CLI_NAME: ${e.message}")
} catch (e: PipelineConfigException) {
    finish("$CLI_NAME: ${e.message}")
} catch (e: FormatException) {
    // A user error, not a crash; the message already carries its `klause <format>:` prefix.
    finish(e.message.orEmpty())
} catch (e: UnsoundnessException) {
    printErrorLine("$CLI_NAME: UNSOUND: ${e.message}")
    printErrorLine(e.stackTraceToString())
    EXIT_UNSOUND
} catch (e: IllegalArgumentException) {
    finish("$CLI_NAME: ${e.message}")
}

private fun finish(text: String, succeeded: Boolean = false): Int {
    if (succeeded) println(text) else printErrorLine(text)
    return if (succeeded) EXIT_OK else EXIT_ERROR
}

private fun run(args: Array<String>, profile: CliProfile) {
    when (val action = parseCliCommand(args, profile)) {
        is CliAction.Output -> println(action.text)
        is CliAction.Solve -> executeSolve(action.options, profile)
    }
}

private fun executeSolve(options: CliOptions, profile: CliProfile) {
    val path = options.inputPath ?: usageError("no input file given")
    val mode = pickMode(options, path, profile.modes)
    if (options.miniZinc.hasAny && !mode.supportsMiniZincFlags) {
        usageError("--ozn, --output-objective, and --output-complete-assignment require MiniZinc/FlatZinc mode")
    }
    if (options.outputFormat != OutputFormat.AUTO && !mode.supportsStructuredOutput) {
        usageError("--output ${options.outputFormat.id} is not supported for interactive SMT-LIB scripts")
    }
    val config = try {
        loadCliConfig()
    } catch (error: IllegalArgumentException) {
        usageError(error.message.orEmpty())
    }
    val context = RunContext(
        options = options,
        config = config,
        commentPrefix = mode.commentPrefix,
        debugEnabledByEnv = processProperty(CliKnobs.debug) == "true",
        identity = profile.identity,
    )
    val session = mode.newSession()
    profile.beforeSolve(context)
    context.resetInvocationStatistics()
    if (session.runCommands(path, context)) return
    var structured: StructuredOutput? = null
    session.solve(path, context) {
        if (options.outputFormat == OutputFormat.AUTO) {
            session.output(context).sourceQualified(context.sourceSemantics, mode.commentPrefix)
        } else {
            StructuredOutput(
                formatName = mode.names.first(),
                outputFormat = options.outputFormat,
                parseWitness = session::parseWitness,
                enumerate = options.enumerate,
                expectStatistics = context.statistics,
                numerical = context.numerical,
                sourceSemantics = context.sourceSemantics,
            ).also { structured = it }
        }
    }
    structured?.flushFinal()
}

@InternalKlauseApi
fun pickMode(options: CliOptions, path: String, modes: List<CliMode>): CliMode {
    options.formatOverride?.let { fmt ->
        val f = fmt.lowercase()
        return modes.firstOrNull { f in it.names } ?: usageError("unknown format `$fmt`")
    }
    if (path == "-") usageError("reading from stdin (`-`) requires --format <name> (see `$CLI_NAME formats`)")
    val ext = fileExtension(path).lowercase()
    return modes.firstOrNull { ext in it.extensions } ?: usageError(
        if (ext.isEmpty()) {
            "cannot detect format for `$path`; specify --format <name> (see `$CLI_NAME formats`)"
        } else {
            "unrecognized file extension `.$ext`; specify --format <name> (see `$CLI_NAME formats`)"
        },
    )
}
