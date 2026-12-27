package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.booleanSourceSolvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.opbSemantics
import com.eignex.util.io.useSource

// The objective is always a minimization. Satisfaction emits its `v` line after the final status.
internal object OpbMode : CliMode {
    override val names = listOf("opb", "pb", "wbo")
    override val extensions = listOf("opb", "wbo")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(opbSemantics)
            val document = openInputText(path).useSource { Opb.parse(it, overrides) }
            context.clock.sourceRead()
            val size = "bool=${document.numDeclaredVars} statements=${document.statements.size}"
            // Only the declared x1..xN belong in the `v` line, not the auxiliary indicators.
            return booleanSourceSolvable(path, document, size, context) { renderPbModel(document.numDeclaredVars, it) }
        }

        override fun output(context: RunContext): OutputProtocol =
            CompetitionOutput(enumerate = context.options.enumerate)

        override fun parseWitness(rendered: String): ParsedWitness = parseOpbWitness(rendered)
    }
}

internal fun renderPbModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(if (boolValue(v)) " x${v + 1}" else " -x${v + 1}")
}
