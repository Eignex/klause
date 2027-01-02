package com.eignex.klause.cli.mip

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.mode.AmplNlMode
import com.eignex.klause.cli.mode.LpMode
import com.eignex.klause.cli.mode.MpsMode
import com.eignex.klause.cli.runCliMain

/** Runs the standalone MPS, LP, and AMPL NL CLI. */
fun main(args: Array<String>) {
    val identity = CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine())
    runCliMain(args, CliProfile(identity, listOf(MpsMode, LpMode, AmplNlMode)))
}
