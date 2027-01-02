package com.eignex.klause.cli.smt

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.command.solverCliProfile
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.runCliMain

internal val SMT_PROFILE: CliProfile = solverCliProfile(
    CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine()),
    listOf(SmtLibMode),
)

/** Runs the standalone SMT-LIB2 CLI. */
fun main(args: Array<String>) {
    runCliMain(args, SMT_PROFILE)
}
