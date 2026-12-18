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
import com.eignex.klause.cli.output.parseXcspWitness
import com.eignex.klause.formats.xcsp3.Xcsp3
import com.eignex.klause.formats.xcsp3.xcsp3Semantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.toLinearObjective
import com.eignex.util.io.useSource

internal object Xcsp3Mode : CliMode {
    override val names = listOf("xcsp3", "xcsp")
    override val extensions = listOf("xml", "xcsp", "xcsp3")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(xcsp3Semantics)
            // Parsing only reads; the base bake runs as presolve step 0, bounded by the presolve deadline.
            val parsed = openInputText(path).useSource { source ->
                Xcsp3.parse(source, context.config.problemSettings(), semanticOverrides = overrides)
            }
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: bool=${parsed.problem.numBoolVars} int=${parsed.problem.numIntVars} " +
                    "factors=${parsed.problem.numFactors}"
            }
            val names = parsed.intVarNames
            val render: (Sample) -> String = { s -> renderInstantiation(names, s) }
            return sourceSolvable(
                parsed.problem,
                parsed.objective?.toLinearObjective(),
                parsed.sense == ObjectiveSense.MAXIMIZE,
                context,
                render,
                { assignment -> renderInstantiation(names, assignment::intValue) },
                definedVars = parsed.definedVars,
                definitionHints = parsed.definitionHints,
            )
        }

        override fun output(context: RunContext): OutputProtocol = XcspOutput()

        override fun parseWitness(rendered: String): ParsedWitness = parseXcspWitness(rendered)
    }
}

internal fun renderInstantiation(names: Map<String, Int>, s: Sample): String =
    renderInstantiation(names) { s.intValue(it).toString() }

private fun renderInstantiation(names: Map<String, Int>, intValue: (Int) -> String): String {
    val list = names.keys.joinToString(" ")
    val values = names.values.joinToString(" ") { intValue(it) }
    return "v <instantiation> <list> $list </list> <values> $values </values> </instantiation>"
}

internal class XcspOutput : BufferedBestOutput() {
    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.OPTIMAL -> "s OPTIMUM FOUND"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    // XCSP comments track search shape only.
    override fun keepStat(key: String): Boolean = key !in XCSP_OMITTED_KEYS

    private companion object {
        private val XCSP_OMITTED_KEYS = setOf("learned", "relearned")
    }
}
