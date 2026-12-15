package com.eignex.klause.formats.opb

import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

/** Raised when an OPB/WBO document is malformed. */
class OpbFormatException(msg: String) : FormatException("OPB", msg)

/** OPB/WBO format facade. It parses external syntax into an immutable source document. */
object Opb {

    /** Parse OPB [text] into an [OpbDocument]. */
    fun parse(text: String): OpbDocument = parse(StringCharSource(text))

    /** Parse an OPB [source] into an [OpbDocument], consuming it line by line. */
    fun parse(source: CharSource): OpbDocument = OpbSyntax.parse(source)

    /** Parse and lower an OPB or WBO [source], releasing parsed statements as they are lowered. */
    fun parseProblem(
        source: CharSource,
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): OpbProblem {
        val statements = ArrayDeque<OpbStatement>()
        val numDeclaredVars = OpbSyntax.read(source, statements::addLast)
        return OpbDecoder.decode(
            numDeclaredVars,
            generateSequence { statements.removeFirstOrNull() }.iterator(),
            settings,
            opbSemantics.resolve(semanticOverrides),
        )
    }
}
