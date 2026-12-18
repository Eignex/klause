package com.eignex.klause.cli.mode

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.BufferedBestOutput
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.Verdict
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.wcnfSemantics
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.evaluateCost
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.util.io.useSource

internal object WcnfMode : CliMode {
    override val names = listOf("wcnf", "maxsat")
    override val extensions = listOf("wcnf")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(wcnfSemantics)
            val parsed = openInputText(path).useSource {
                Dimacs.parseWcnfSource(it, context.config.problemSettings(), semanticOverrides = overrides)
            }
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: vars=${parsed.numOriginalBoolVars} " +
                    "auxiliaries=${parsed.problem.numBoolVars - parsed.numOriginalBoolVars} " +
                    "factors=${parsed.problem.numFactors} soft-clauses=${parsed.numSoftClauses}"
            }
            val render: (Sample) -> String = { s -> renderWcnfModel(parsed.numOriginalBoolVars, s) }
            return attachedSourceSolvable(
                SourceAttachment(parsed), context,
                { assignment -> renderWcnfModel(parsed.numOriginalBoolVars, assignment::boolValue) },
                admissionElapsedMs = 0L,
                renderFinite = render,
                exactObjectiveValue = parsed::evaluateCost,
            )
        }

        override fun output(context: RunContext): OutputProtocol = WcnfOutput()

        override fun parseWitness(rendered: String): ParsedWitness = parseWcnfWitness(rendered)
    }
}

internal fun renderWcnfModel(numOriginalVars: Int, s: Sample): String =
    renderWcnfModel(numOriginalVars, s::boolValue)

private fun renderWcnfModel(numOriginalVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v ")
    for (v in 0 until numOriginalVars) append(if (boolValue(v)) '1' else '0')
}

internal class WcnfOutput : BufferedBestOutput() {
    override val commentPrefix: String = "c"
    override val streamObjective: Boolean = true
    override val streamFiniteWitness: Boolean = true

    override fun statusLine(verdict: Verdict): String = when (verdict) {
        Verdict.SATISFIABLE, Verdict.BEST_FOUND, Verdict.UNBOUNDED -> "s SATISFIABLE"
        Verdict.OPTIMAL -> "s OPTIMUM FOUND"
        Verdict.UNSATISFIABLE -> "s UNSATISFIABLE"
        Verdict.UNKNOWN -> "s UNKNOWN"
    }

    // Clause-learning counters are irrelevant to the MaxSAT search shape reported here.
    override fun keepStat(key: String): Boolean = key !in MAXSAT_OMITTED_KEYS

    private companion object {
        private val MAXSAT_OMITTED_KEYS = setOf("learned", "relearned")
    }
}
