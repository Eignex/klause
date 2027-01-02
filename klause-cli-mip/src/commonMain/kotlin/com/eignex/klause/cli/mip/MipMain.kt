package com.eignex.klause.cli.mip

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.command.solverCliProfile
import com.eignex.klause.cli.mode.AmplNlMode
import com.eignex.klause.cli.mode.LpMode
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.runCliMain

internal val MIP_PROFILE: CliProfile = solverCliProfile(
    CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine()),
    listOf(MpsMode, LpMode, AmplNlMode),
)

/** Runs the standalone MPS, LP, and AMPL NL CLI. */
fun main(args: Array<String>) {
    runCliMain(args, MIP_PROFILE)
}
