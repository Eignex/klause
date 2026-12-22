package com.eignex.klause.cli.mode

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.openInputText
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.cli.output.parseWcnfWitness
import com.eignex.klause.formats.dimacs.Dimacs
import com.eignex.klause.formats.dimacs.wcnfSemantics
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.util.io.useSource

internal object WcnfMode : CliMode {
    override val names = listOf("wcnf", "maxsat")
    override val extensions = listOf("wcnf")
    override fun newSession(): ModeSession = Session()

    private class Session : ModeSession {
        override fun load(path: String, context: RunContext): Solvable {
            val overrides = context.sourceOverrides(wcnfSemantics)
            val document = openInputText(path).useSource { Dimacs.parseWcnf(it, overrides) }
            cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
                "parsed ${fileName(path)}: vars=${document.numOriginalBoolVars} " +
                    "hard-clauses=${document.hardClauses.size} soft-clauses=${document.softClauses.size}"
            }
            val render: (Sample) -> String = { s -> renderWcnfModel(document.numOriginalBoolVars, s) }
            return attachedSourceSolvable(
                SourceAttachment(document, context.config.problemSettings()),
                context,
                { assignment -> renderWcnfModel(document.numOriginalBoolVars, assignment::boolValue) },
                admissionElapsedMs = 0L,
                renderFinite = render,
            )
        }

        override fun output(context: RunContext): OutputProtocol = BooleanOptimizationOutput()

        override fun parseWitness(rendered: String): ParsedWitness = parseWcnfWitness(rendered)
    }
}

internal fun renderWcnfModel(numOriginalVars: Int, s: Sample): String =
    renderWcnfModel(numOriginalVars, s::boolValue)

private fun renderWcnfModel(numOriginalVars: Int, boolValue: (Int) -> Boolean): String = buildString {
    append("v ")
    for (v in 0 until numOriginalVars) append(if (boolValue(v)) '1' else '0')
}
