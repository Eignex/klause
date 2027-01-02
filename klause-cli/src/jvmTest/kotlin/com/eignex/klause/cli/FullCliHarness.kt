package com.eignex.klause.cli

internal fun acceptedCli(vararg args: String): String = acceptedCli(CLI_PROFILE, *args)

internal fun refusedCli(vararg args: String): String = refusedCli(CLI_PROFILE, *args)

internal fun solveSource(suffix: String, text: String, vararg args: String): String =
    solveSource(CLI_PROFILE, suffix, text, *args)
