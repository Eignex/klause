package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.io.CharSource
import kotlin.coroutines.cancellation.CancellationException
import kotlin.test.assertIs

internal fun SmtLibDocument.admit(
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    boundCancellation: ExecutionControl = cancellation,
): SmtLibProblem = when (val outcome = prepare(settings, cancellation, boundCancellation)) {
    is DeferredSourceOutcome.Ready -> outcome.metadata as SmtLibProblem
    is DeferredSourceOutcome.Declined -> throw CancellationException(
        outcome.detail ?: "SMT source preparation declined: ${outcome.reason}",
    )
    is DeferredSourceOutcome.Refuted -> error("unexpected SMT refutation")
}

internal fun admitSmt(
    text: String,
    unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
    unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): SmtLibProblem = SmtLib.parse(text, unboundedIntLo, unboundedIntHi, semanticOverrides)
    .admit(settings, cancellation)

internal fun admitSmt(
    source: CharSource,
    unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
    unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): SmtLibProblem = SmtLib.parse(source, unboundedIntLo, unboundedIntHi, semanticOverrides)
    .admit(settings, cancellation)

internal fun admitSmt(
    openSource: () -> CharSource,
    unboundedIntLo: Long = DEFAULT_UNBOUNDED_INT_LO,
    unboundedIntHi: Long = DEFAULT_UNBOUNDED_INT_HI,
    settings: ProblemSettings = KlauseConfig.current.problemSettings(),
    cancellation: ExecutionControl = ExecutionControl.Never,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): SmtLibProblem = SmtLib.parse(openSource, unboundedIntLo, unboundedIntHi, semanticOverrides)
    .admit(settings, cancellation)

internal fun SmtLibProblem.solveSource(): OpenTheoryResult =
    BacktrackSolver.source(model).solve(BacktrackParams(randomSeed = 0L))

internal fun SmtLibProblem.satisfyingAssignment(message: String? = null): OpenTheoryAssignment =
    assertIs<OpenTheoryResult.Sat>(solveSource(), message).assignment
