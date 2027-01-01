package com.eignex.klause.cli.mode

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.driver.Solvable
import com.eignex.klause.cli.driver.attachedSourceSolvable
import com.eignex.klause.cli.fileName
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.cli.output.ParsedWitness
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.ir.SourceSemantics
import com.eignex.klause.solver.source.DeferredSource
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.util.io.CharSource

// A session over a Boolean document. `render` writes only its declared variables, not the auxiliary indicators.
@InternalKlauseApi
class BooleanSourceSession<S : DeferredSource>(
    private val declared: SourceSemantics,
    private val parse: (CharSource, SemanticOverrides) -> S,
    private val size: (S) -> String,
    private val render: (S, (Int) -> Boolean) -> String,
    private val protocol: (enumerate: Boolean) -> OutputProtocol,
    private val witness: (String) -> ParsedWitness,
) : ModeSession {
    override fun load(path: String, context: RunContext): Solvable {
        val document = context.readSource(path, declared, parse)
        cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
            "parsed ${fileName(path)}: ${size(document)}"
        }
        return attachedSourceSolvable(
            SourceAttachment(document, context.config.problemSettings()),
            context,
            { assignment -> render(document, assignment::boolValue) },
            renderFinite = { sample -> render(document, sample::boolValue) },
        )
    }

    override fun output(context: RunContext): OutputProtocol = protocol(context.options.enumerate)

    override fun parseWitness(rendered: String): ParsedWitness = witness(rendered)
}
