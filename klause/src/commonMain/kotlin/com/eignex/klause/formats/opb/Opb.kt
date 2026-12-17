package com.eignex.klause.formats.opb

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource
import com.eignex.util.io.useSource

/** Raised when an OPB/WBO document is malformed. */
class OpbFormatException(msg: String) : FormatException("OPB", msg)

/** OPB/WBO format facade. It parses external syntax into an immutable source document. */
object Opb {

    /** Parse OPB [text] into an [OpbDocument]. */
    fun parse(text: String): OpbDocument = parse(StringCharSource(text))

    /** Parse an OPB [source] into an [OpbDocument], consuming it line by line. */
    fun parse(source: CharSource): OpbDocument = OpbSyntax.parse(source)

    /**
     * Parse and lower an OPB or WBO input. [openSource] returns a fresh source over the same input on
     * each pass. The parser closes each source after use.
     */
    fun parseProblem(
        openSource: () -> CharSource,
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): OpbProblem {
        val header = openSource().useSource(OpbSyntax::sourceHeader)
        val decoder = OpbDecoder.Lowering(
            header.numDeclaredVars, settings, opbSemantics.resolve(semanticOverrides), header.softTop,
        )
        openSource().useSource { OpbSyntax.read(it, header.numDeclaredVars, decoder::accept) }
        return decoder.finish()
    }
}
