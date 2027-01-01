package com.eignex.klause.cli.minizinc

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.mode.MiniZincMode
import com.eignex.klause.cli.runCliMain

/** Runs the standalone MiniZinc/FlatZinc CLI. */
fun main(args: Array<String>) {
    val identity = CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine())
    runCliMain(args, CliProfile(identity, listOf(MiniZincMode)) { listOf(MinizincCommand(identity, it)) })
}
