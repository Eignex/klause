package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.util.io.CharSource
import com.eignex.util.io.useSource

// Matched in order by `--format` name or file extension.
internal val MODES: List<CliMode> =
    listOf(MiniZincMode, Xcsp3Mode, SmtLibMode, DimacsMode, OpbMode, WcnfMode, MpsMode, LpMode, AmplNlMode)

// Created fresh per run so mode-specific state never leaks between invocations.
internal interface ModeSession {
    fun load(path: String, context: RunContext): Solvable
    fun output(context: RunContext): OutputProtocol

    fun parseWitness(rendered: String): ParsedWitness = ParsedWitness(rawText = rendered.trim())

    // Returns false to use the single-source driver.
    fun runCommands(path: String, context: RunContext): Boolean = false
}

// Stateless; per-run state lives in the ModeSession it creates.
internal interface CliMode {
    // `--format` names; the first is canonical.
    val names: List<String>

    // Lowercase, no dot.
    val extensions: List<String>

    // Diagnostic/comment line prefix for this format's output protocol.
    val commentPrefix: String get() = "c"

    fun newSession(): ModeSession
}

// Reads and parses the input under the caller's semantic overrides of its declared semantics.
internal fun <T> RunContext.readSource(
    path: String,
    declared: SourceSemantics,
    parse: (CharSource, SemanticOverrides) -> T,
): T {
    val overrides = sourceOverrides(declared)
    return openInputText(path).useSource { parse(it, overrides) }.also { clock.sourceRead() }
}
