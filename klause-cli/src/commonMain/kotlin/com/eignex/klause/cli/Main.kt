package com.eignex.klause.cli

import com.eignex.klause.cli.command.CLI_NAME
import com.eignex.klause.cli.command.CliAction
import com.eignex.klause.cli.command.parseCliCommand
import com.eignex.klause.cli.config.CliKnobs
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.config.OutputFormat
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.SolveCore
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.mode.MODES
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.output.StructuredOutput
import com.eignex.klause.cli.output.sourceQualified
import com.eignex.klause.formats.FormatException
import com.eignex.klause.formats.mps.MpsLoweringException
import com.eignex.klause.formats.opb.OpbLoweringException
import com.eignex.klause.solver.pipeline.EngineParams
import com.eignex.klause.solver.pipeline.PipelineConfigException
import com.eignex.klause.solver.result.UnsoundnessException
import com.eignex.util.process.exitProcess
import com.eignex.util.process.printErrorLine
import com.eignex.util.process.processProperty
import com.eignex.util.runtime.diagnostics.startHeapPeakSampler
import com.github.ajalt.clikt.core.CliktError
import com.github.ajalt.clikt.core.PrintHelpMessage
import com.github.ajalt.clikt.core.PrintMessage
import com.github.ajalt.clikt.core.UsageError

/** Solves one instance or runs a CLI subcommand (`solve`, `minizinc`, `params`, `formats`, `completions`). */
fun main(args: Array<String>) {
    val code = runCli(args)
    if (code != EXIT_OK) exitProcess(code)
}

// A verdict the solver itself refuted gets its own code so no harness mistakes it for a bad input.
private const val EXIT_OK = 0
private const val EXIT_ERROR = 2
private const val EXIT_UNSOUND = 3

// Returns the exit code instead of exiting, so the error boundary is testable.
internal fun runCli(args: Array<String>): Int = try {
    run(args)
    EXIT_OK
} catch (e: PrintHelpMessage) {
    val text = e.context?.command?.getFormattedHelp(e).orEmpty()
    if (e.statusCode == 0 && args.isNotEmpty()) {
        println(text)
        EXIT_OK
    } else {
        printErrorLine(text)
        EXIT_ERROR
    }
} catch (e: PrintMessage) {
    val text = e.message.orEmpty()
    if (e.statusCode == 0) {
        println(text)
        EXIT_OK
    } else {
        printErrorLine(text)
        EXIT_ERROR
    }
} catch (e: UsageError) {
    val text = e.context?.command?.getFormattedHelp(e) ?: "$CLI_NAME: ${e.message.orEmpty()}"
    printErrorLine(text)
    EXIT_ERROR
} catch (e: CliktError) {
    printErrorLine("$CLI_NAME: ${e.message.orEmpty()}")
    EXIT_ERROR
} catch (e: CliUsageException) {
    printErrorLine("$CLI_NAME: ${e.message}")
    EXIT_ERROR
} catch (e: CliIoException) {
    printErrorLine("$CLI_NAME: ${e.message}")
    EXIT_ERROR
} catch (e: PipelineConfigException) {
    printErrorLine("$CLI_NAME: ${e.message}")
    EXIT_ERROR
} catch (e: FormatException) {
    // A user error, not a crash; the message already carries its `klause <format>:` prefix.
    printErrorLine(e.message.orEmpty())
    EXIT_ERROR
} catch (e: MpsLoweringException) {
    printErrorLine("klause ${e.message.orEmpty()}")
    EXIT_ERROR
} catch (e: OpbLoweringException) {
    printErrorLine("klause ${e.message.orEmpty()}")
    EXIT_ERROR
} catch (e: UnsoundnessException) {
    printErrorLine("$CLI_NAME: UNSOUND: ${e.message}")
    printErrorLine(e.stackTraceToString())
    EXIT_UNSOUND
} catch (e: IllegalArgumentException) {
    printErrorLine("$CLI_NAME: ${e.message}")
    EXIT_ERROR
}

private fun run(args: Array<String>) {
    when (val action = parseCliCommand(args)) {
        is CliAction.Output -> println(action.text)
        is CliAction.Solve -> executeSolve(action.options)
    }
}

private fun executeSolve(options: CliOptions) {
    val path = options.inputPath ?: usageError("no input file given")
    val mode = pickMode(options, path)
    if (options.miniZinc.hasAny && mode != MiniZincMode) {
        usageError("--ozn, --output-objective, and --output-complete-assignment require MiniZinc/FlatZinc mode")
    }
    if (options.outputFormat != OutputFormat.AUTO && mode == SmtLibMode) {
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
    )
    val session = mode.newSession()
    // The sampler cannot see backwards, so it starts before the parse; only for the dry-run diagnostic.
    if (EngineParams(context.params.solverParams).bool("dry-run-presolve") == true) startHeapPeakSampler()
    context.resetInvocationStatistics()
    if (session.runCommands(path, context)) return
    val loadStart = nowMillis()
    val solvable = session.load(path, context)
    context.loadElapsedMs = nowMillis() - loadStart
    val structured = if (options.outputFormat == OutputFormat.AUTO) null else StructuredOutput(
        formatName = mode.names.first(),
        outputFormat = options.outputFormat,
        parseWitness = session::parseWitness,
        enumerate = options.allSolutions || (options.solutionCap ?: 1L) > 1L,
        expectStatistics = context.statistics,
    )
    val output = structured ?: session.output(context).sourceQualified(context.sourceSemantics, mode.commentPrefix)
    SolveCore.solve(solvable, context, output)
    structured?.flushFinal()
}

internal fun pickMode(options: CliOptions, path: String): CliMode {
    options.formatOverride?.let { fmt ->
        val f = fmt.lowercase()
        return MODES.firstOrNull { f in it.names } ?: usageError("unknown format `$fmt`")
    }
    if (path == "-") usageError("reading from stdin (`-`) requires --format <name> (see `$CLI_NAME formats`)")
    val ext = fileExtension(path).lowercase()
    return MODES.firstOrNull { ext in it.extensions } ?: usageError(
        if (ext.isEmpty()) {
            "cannot detect format for `$path`; specify --format <name> (see `$CLI_NAME formats`)"
        } else {
            "unrecognized file extension `.$ext`; specify --format <name> (see `$CLI_NAME formats`)"
        },
    )
}
