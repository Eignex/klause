package com.eignex.klause.formats.opb

import com.eignex.klause.formats.FormatException
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.util.io.CharSource
import com.eignex.util.io.StringCharSource

/** Raised when an OPB/WBO document is malformed. */
class OpbFormatException(msg: String) : FormatException("OPB", msg)

/** OPB/WBO format facade. It parses external syntax into an immutable source document. */
object Opb {

    /** Parse OPB [text] into an [OpbDocument]. */
    fun parse(
        text: String,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): OpbDocument = parse(StringCharSource(text), semanticOverrides)

    /** Parse an OPB [source] into an [OpbDocument], consuming it line by line. */
    fun parse(
        source: CharSource,
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): OpbDocument = OpbSyntax.parse(source, opbSemantics.resolve(semanticOverrides))
}
