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
import com.eignex.klause.cli.output.parseOpbWitness
import com.eignex.klause.formats.opb.Opb
import com.eignex.klause.formats.opb.opbSemantics
import com.eignex.klause.formats.opb.toProblem
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.util.io.useSource

internal expect fun isRegularInputFile(path: String): Boolean

// The objective is always a minimization. Satisfaction emits its `v` line after the final status.
internal object OpbMode : CliMode {
    override val names = listOf("opb", "pb", "wbo")
    override val extensions = listOf("opb", "wbo")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(opbSemantics)
            val settings = context.config.problemSettings()
            val parsed = if (path != "-" && isRegularInputFile(path)) {
                Opb.parseProblem({ openInputText(path) }, settings, semanticOverrides = overrides)
            } else {
                openInputText(path).useSource { Opb.parse(it) }.toProblem(settings, semanticOverrides = overrides)
            }
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: bool=${parsed.problem.numBoolVars} factors=${parsed.problem.numFactors}"
            }
            // Only the declared x1..xN belong in the `v` line, not the auxiliary indicators.
            val render: (Sample) -> String = { s -> renderPbModel(parsed.numDeclaredVars, s) }
            return sourceSolvable(
                parsed.problem, parsed.objective?.toLinearObjective(), false, context, render,
                { assignment -> renderPbModel(parsed.numDeclaredVars, assignment::boolValue) },
                boolFolds = parsed.boolFolds,
            )
        }

        override fun output(context: RunContext): OutputProtocol = OpbOutput()

        override fun parseWitness(rendered: String): ParsedWitness = parseOpbWitness(rendered)
    }
}

internal fun renderPbModel(numVars: Int, s: Sample): String = renderPbModel(numVars, s::boolValue)

private fun renderPbModel(numVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v")
    for (v in 0 until numVars) append(if (boolValue(v)) " x${v + 1}" else " -x${v + 1}")
}

internal class OpbOutput : BufferedBestOutput() {
    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true
    override val streamFiniteWitness: Boolean = true

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.OPTIMAL -> "s OPTIMUM FOUND"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    // Clause-learning counters are irrelevant to the PB search shape reported here.
    override fun keepStat(key: String): Boolean = key !in PB_OMITTED_KEYS

    private companion object {
        private val PB_OMITTED_KEYS = setOf("learned", "relearned")
    }
}
