package com.eignex.klause.cli.mode

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.sourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.parseDimacsWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.dimacsSemantics
import com.eignex.klause.formats.dimacs.toProblem
import com.eignex.klause.solver.Sample
import com.eignex.util.io.useSource

internal object DimacsMode : CliMode {
    override val names = listOf("dimacs", "cnf", "sat")
    override val extensions = listOf("cnf")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(dimacsSemantics)
            val problem = openInputText(path).useSource { Dimacs.parse(it) }.toProblem(
                context.config.problemSettings(), semanticOverrides = overrides,
            )
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: bool=${problem.numBoolVars} factors=${problem.numFactors}"
            }
            val render: (Sample) -> String = { s -> renderDimacsModel(problem.numBoolVars, s) }
            return sourceSolvable(
                problem, null, false, context, render,
                { assignment -> renderDimacsModel(problem.numBoolVars, assignment::boolValue) },
            )
        }

        override fun output(context: RunContext): OutputProtocol = DimacsOutput()

        override fun parseWitness(rendered: String): ParsedWitness = parseDimacsWitness(rendered)
    }
}

internal fun renderDimacsModel(numVars: Int, s: Sample): String = renderDimacsModel(numVars, s::boolValue)

private fun renderDimacsModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(" ${if (boolValue(v)) v + 1 else -(v + 1)}")
    append(" 0")
}

internal class DimacsOutput : BufferedBestOutput() {
    override val commentPrefix: String = "c"

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.OPTIMAL, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    override fun keepStat(key: String): Boolean = true
}
