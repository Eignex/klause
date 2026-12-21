package com.eignex.klause.formats.smtlib

import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.util.ExecutionControl
import kotlin.coroutines.cancellation.CancellationException

/** An independent command snapshot, including the assumptions of a single session query. */
class SmtSessionSnapshot internal constructor(
    private val commands: List<SExpr>,
    private val cancellation: ExecutionControl,
) {
    /** Admit the snapshot under its session's execution control. */
    fun parse(
        settings: ProblemSettings = KlauseConfig.current.problemSettings(),
        semanticOverrides: SemanticOverrides = SemanticOverrides(),
    ): SmtLibProblem {
        val semantics = resolveSmtLibSemantics(DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI, semanticOverrides)
        return try {
            admitSmtCommands(commands, DEFAULT_UNBOUNDED_INT_LO, DEFAULT_UNBOUNDED_INT_HI, settings, cancellation,
                semantics)
        } catch (_: PolynomialSourceInterrupted) {
            throw CancellationException("SMT source admission interrupted")
        }
    }
}
