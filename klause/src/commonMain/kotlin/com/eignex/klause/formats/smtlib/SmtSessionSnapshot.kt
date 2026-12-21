package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.util.ExecutionControl

/** An independent command snapshot, including the assumptions of a single session query. */
class SmtSessionSnapshot internal constructor(
    private val commands: List<SExpr>,
    private val cancellation: ExecutionControl,
) {
    /** Admit the snapshot under its session's execution control. */
    fun parse(
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): SmtLibProblem = admitSmtSource(
        DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI, settings, cancellation, semanticOverrides,
    ) { commands }
}
