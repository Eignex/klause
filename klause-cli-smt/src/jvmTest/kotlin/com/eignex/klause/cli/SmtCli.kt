package com.eignex.klause.cli

import com.eignex.klause.cli.smt.SMT_PROFILE

internal fun runCli(args: Array<String>): Int = runCli(args, SMT_PROFILE)

internal fun acceptedCli(vararg args: String): String = acceptedCli(SMT_PROFILE, *args)

internal fun refusedCli(vararg args: String): String = refusedCli(SMT_PROFILE, *args)

internal fun solveSource(suffix: String, text: String, vararg args: String): String =
    solveSource(SMT_PROFILE, suffix, text, *args)
