package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.SemanticOverrides

/** An independent command snapshot, including the assumptions of a single session query. */
class SmtSessionSnapshot internal constructor(
    private val commands: List<SExpr>,
) {
    /** Wrap the captured commands as an immutable [SmtLibDocument] for budgeted preparation. */
    fun parse(semanticOverrides: SemanticOverrides = SemanticOverrides()): SmtLibDocument =
        SmtLib.parseCommands(commands, semanticOverrides = semanticOverrides)
}
