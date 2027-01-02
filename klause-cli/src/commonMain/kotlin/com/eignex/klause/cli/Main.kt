package com.eignex.klause.cli

import com.eignex.klause.cli.command.solverCliProfile
import com.eignex.klause.cli.config.CliOptions
import com.eignex.klause.cli.minizinc.MinizincCommand
import com.eignex.klause.cli.mode.CliMode
import com.eignex.klause.cli.mode.MODES

internal val CLI_IDENTITY: CliIdentity =
    CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine())

internal val CLI_PROFILE: CliProfile =
    solverCliProfile(CLI_IDENTITY, MODES) { onAction -> listOf(MinizincCommand(CLI_IDENTITY, onAction)) }

/** Solves one instance or runs a CLI subcommand (`solve`, `minizinc`, `params`, `formats`, `completions`). */
fun main(args: Array<String>) = runCliMain(args, CLI_PROFILE)

// Returns the exit code instead of exiting, so the error boundary is testable.
internal fun runCli(args: Array<String>): Int = runCli(args, CLI_PROFILE)

internal fun pickMode(options: CliOptions, path: String): CliMode = pickMode(options, path, MODES)
