package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.opbSemantics

// The objective is always a minimization. Satisfaction emits its `v` line after the final status.
internal object OpbMode : CliMode {
    override val names = listOf("opb", "pb", "wbo")
    override val extensions = listOf("opb", "wbo")
    override fun newSession(): ModeSession = BooleanSourceSession(
        opbSemantics,
        parse = { source, overrides -> Opb.parse(source, overrides) },
        size = { "bool=${it.numDeclaredVars} statements=${it.statements.size}" },
        render = { document, value -> renderPbModel(document.numDeclaredVars, value) },
        protocol = { CompetitionOutput(enumerate = it) },
        witness = ::parseOpbWitness,
    )
}

internal fun renderPbModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(if (boolValue(v)) " x${v + 1}" else " -x${v + 1}")
}
