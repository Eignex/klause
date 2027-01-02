package com.eignex.klause.cli.command

import com.eignex.klause.cli.CLI_PROFILE

internal fun parseCliCommand(args: Array<String>): CliAction = parseCliCommand(args, CLI_PROFILE)
