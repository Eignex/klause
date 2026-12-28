package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.wcnfSemantics

internal object WcnfMode : CliMode {
    override val names = listOf("wcnf", "maxsat")
    override val extensions = listOf("wcnf")
    override fun newSession(): ModeSession = BooleanSourceSession(
        wcnfSemantics,
        parse = { source, overrides -> Dimacs.parseWcnf(source, overrides) },
        size = {
            "vars=${it.numOriginalBoolVars} hard-clauses=${it.hardClauses.size} soft-clauses=${it.softClauses.size}"
        },
        render = { document, value -> renderWcnfModel(document.numOriginalBoolVars, value) },
        protocol = { CompetitionOutput(enumerate = it) },
        witness = ::parseWcnfWitness,
    )
}

internal fun renderWcnfModel(numOriginalVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v ")
    for (v in 0 until numOriginalVars) append(if (boolValue(v)) '1' else '0')
}
