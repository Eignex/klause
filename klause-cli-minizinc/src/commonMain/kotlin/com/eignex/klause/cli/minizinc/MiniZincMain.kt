package com.eignex.klause.cli.minizinc

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.command.solverCliProfile
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.runCliMain

internal val MINIZINC_IDENTITY: CliIdentity =
    CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine())

internal val MINIZINC_PROFILE: CliProfile = solverCliProfile(
    MINIZINC_IDENTITY,
    listOf(MiniZincMode),
) { listOf(MinizincCommand(MINIZINC_IDENTITY, it)) }

/** Runs the standalone MiniZinc/FlatZinc CLI. */
fun main(args: Array<String>) {
    runCliMain(args, MINIZINC_PROFILE)
}
