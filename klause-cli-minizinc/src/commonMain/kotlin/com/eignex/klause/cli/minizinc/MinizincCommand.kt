package com.eignex.klause.cli.minizinc

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.CliIdentity
import com.eignex.klause.cli.command.CliAction
import com.github.ajalt.clikt.core.CliktCommand
import com.github.ajalt.clikt.core.Context
import com.github.ajalt.clikt.core.subcommands
import com.github.ajalt.clikt.parameters.options.option

@InternalKlauseApi
class MinizincCommand(
    identity: CliIdentity,
    onAction: (CliAction) -> Unit,
) : CliktCommand(name = "minizinc") {
    init {
        subcommands(
            MinizincInstallCommand(identity, onAction),
            MinizincUninstallCommand(onAction),
        )
    }

    override fun help(context: Context): String =
        "Install or remove Klause's MiniZinc solver configuration and predicate library."

    override fun run() = Unit
}

private class MinizincInstallCommand(
    private val identity: CliIdentity,
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "install") {
    val dir by option(
        "--dir",
        metavar = "DIR",
        help = "MiniZinc user config directory (default: ~/.minizinc)",
    )
    val executable by option(
        "--executable",
        metavar = "PATH",
        help = "Klause executable path to record in klause.msc (default: detected automatically)",
    )

    override fun help(context: Context): String =
        "Install klause.msc and the embedded predicate library into MiniZinc's user config directory."

    override fun run() {
        val result = MiniZincInstaller.install(dir, executable, identity)
        val text = buildString {
            appendLine("Installed MiniZinc solver configuration:")
            appendLine("  config:     ${result.configPath}")
            appendLine("  library:    ${result.libraryDir} (${result.fileCount} files)")
            appendLine("  executable: ${result.executablePath}")
            appendLine()
            appendLine("Verify with:")
            appendLine("  minizinc --solvers | grep -i klause")
            append("  minizinc --solver klause model.mzn")
        }
        onAction(CliAction.Output(text))
    }
}

private class MinizincUninstallCommand(
    private val onAction: (CliAction) -> Unit,
) : CliktCommand(name = "uninstall") {
    val dir by option(
        "--dir",
        metavar = "DIR",
        help = "MiniZinc user config directory (default: ~/.minizinc)",
    )

    override fun help(context: Context): String =
        "Remove klause.msc and the installed predicate library from MiniZinc's user config directory."

    override fun run() {
        val result = MiniZincInstaller.uninstall(dir)
        val text = if (!result.removedConfig && !result.removedLibrary) {
            "No Klause MiniZinc installation found at ${result.configPath}."
        } else {
            buildString {
                appendLine("Removed Klause MiniZinc installation:")
                if (result.removedConfig) appendLine("  config:  ${result.configPath}")
                if (result.removedLibrary) appendLine("  library: ${result.libraryDir}")
            }.trimEnd()
        }
        onAction(CliAction.Output(text))
    }
}
