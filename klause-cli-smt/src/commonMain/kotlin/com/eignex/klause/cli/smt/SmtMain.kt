package com.eignex.klause.cli.smt

import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.CliProfile
import com.eignex.klause.cli.mode.SmtLibMode
import com.eignex.klause.cli.runCliMain

/** Runs the standalone SMT-LIB2 CLI. */
fun main(args: Array<String>) {
    val identity = CliIdentity(BuildInfo.ID, BuildInfo.NAME, BuildInfo.VERSION, BuildInfo.versionLine())
    runCliMain(args, CliProfile(identity, listOf(SmtLibMode)))
}
