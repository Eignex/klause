package com.eignex.klause.cli.mode

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.booleanSourceSolvable
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.wcnfSemantics
import com.eignex.util.io.useSource

internal object WcnfMode : CliMode {
    override val names = listOf("wcnf", "maxsat")
    override val extensions = listOf("wcnf")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(wcnfSemantics)
            val document = openInputText(path).useSource { Dimacs.parseWcnf(it, overrides) }
            context.clock.sourceRead()
            val size = "vars=${document.numOriginalBoolVars} hard-clauses=${document.hardClauses.size} " +
                "soft-clauses=${document.softClauses.size}"
            return booleanSourceSolvable(path, document, size, context) {
                renderWcnfModel(document.numOriginalBoolVars, it)
            }
        }

        override fun output(context: RunContext): OutputProtocol =
            CompetitionOutput(enumerate = context.options.enumerate)

        override fun parseWitness(rendered: String): ParsedWitness = parseWcnfWitness(rendered)
    }
}

internal fun renderWcnfModel(numOriginalVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v ")
    for (v in 0 until numOriginalVars) append(if (boolValue(v)) '1' else '0')
}
