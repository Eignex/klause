package com.eignex.klause.cli.mode

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.SolverModeSession
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.source.SourceAttachment

private fun solverDiscreteMode(format: DiscreteFormat): CliMode = object : CliMode {
    override val names: List<String> get() = format.names
    override val extensions: List<String> get() = format.extensions
    override fun newSession(): SolverModeSession = object : SolverModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val parsed = context.readSource(path, format.declared) { chars, overrides ->
                format.parse(chars, overrides, context.config.problemSettings())
            }
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: ${parsed.sizeSummary}"
            }
            return when (parsed) {
                is ParsedDiscrete.Deferred -> attachedSourceSolvable(
                    SourceAttachment(parsed.source, context.config.problemSettings()),
                    context,
                    { parsed.renderBool(it::boolValue) },
                    renderFinite = { parsed.renderBool(it::boolValue) },
                )
                is ParsedDiscrete.Xcsp -> sourceSolvable(
                    parsed.problem, parsed.minimizedObjective, parsed.maximize, context,
                    render = { s -> parsed.renderInt { s.intValue(it).toString() } },
                    renderOpen = { a -> parsed.renderInt(a::intValue) },
                    definedVars = parsed.definedVars, definitionHints = parsed.definitionHints,
                )
            }
        }

        override fun output(context: RunContext): OutputProtocol = format.protocol(context.options.enumerate)
        override fun parseWitness(rendered: String): ParsedWitness = format.witness(rendered)
    }
}

internal val DimacsMode: CliMode = solverDiscreteMode(DIMACS_FORMAT)
internal val WcnfMode: CliMode = solverDiscreteMode(WCNF_FORMAT)
internal val OpbMode: CliMode = solverDiscreteMode(OPB_FORMAT)
internal val Xcsp3Mode: CliMode = solverDiscreteMode(XCSP3_FORMAT)

// Matched in order by `--format` name or file extension.
internal val MODES: List<CliMode> =
    listOf(MiniZincMode, Xcsp3Mode, SmtLibMode, DimacsMode, OpbMode, WcnfMode, MpsMode, LpMode, AmplNlMode)
