package com.eignex.klause.cli.mode

import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.parseDimacsWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.dimacsSemantics

internal object DimacsMode : CliMode {
    override val names = listOf("dimacs", "cnf", "sat")
    override val extensions = listOf("cnf")
    override fun newSession(): ModeSession = BooleanSourceSession(
        dimacsSemantics,
        parse = { source, overrides -> Dimacs.parse(source, overrides) },
        size = { "bool=${it.numBoolVars} clauses=${it.clauses.size}" },
        render = { document, value -> renderDimacsModel(document.numBoolVars, value) },
        protocol = ::DimacsOutput,
        witness = ::parseDimacsWitness,
    )
}

private fun renderDimacsModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(" ${if (boolValue(v)) v + 1 else -(v + 1)}")
    append(" 0")
}

internal class DimacsOutput(enumerate: Boolean = false) : BufferedBestOutput(streamEnumeratedWitness = enumerate) {
    override val commentPrefix: String = "c"

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.OPTIMAL, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    override fun keepStat(key: String): Boolean = true
}
