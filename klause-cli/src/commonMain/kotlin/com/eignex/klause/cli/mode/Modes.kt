package com.eignex.klause.cli.mode

// Matched in order by `--format` name or file extension.
internal val MODES: List<CliMode> =
    listOf(MiniZincMode, Xcsp3Mode, SmtLibMode, DimacsMode, OpbMode, WcnfMode, MpsMode, LpMode, AmplNlMode)
