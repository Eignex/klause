package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.presolve.PresolveConfig
import com.eignex.klause.result.SolveResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.DeferredSourceOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveCallbacks
import com.eignex.klause.solver.pipeline.FiniteSolveOutcome
import com.eignex.klause.solver.pipeline.FiniteSolveRequest
import com.eignex.klause.solver.pipeline.FiniteSolveVerdict
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.OpenTheoryExecution
import com.eignex.klause.solver.pipeline.OpenTheoryResult
import com.eignex.klause.solver.pipeline.SourceExecutionCallbacks
import com.eignex.klause.solver.pipeline.SourceExecutionRequest
import com.eignex.klause.solver.pipeline.SourceExecutionResult
import com.eignex.klause.solver.pipeline.SourceFiniteControls
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.prepareSource
import com.eignex.klause.solver.source
import com.eignex.klause.stats.SolveStats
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

// Solves through the shared source setup without presolve. `params` configure the engine of a finite route.
internal fun SmtLibProblem.solveThroughSetup(
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
): OpenTheoryResult {
    var sample: Sample? = null
    val result = SourceSetup.execute(
        SourceExecutionRequest(
            prepareSource(source),
            finiteRequest = { FiniteSolveRequest(it, SourceFiniteControls.Backtrack(params)) },
            presolveConfig = PresolveConfig.NONE,
        ),
        SourceExecutionCallbacks(finite = FiniteSolveCallbacks({ sample = it }, { sample = it.sample })),
    )
    return when (result) {
        is SourceExecutionResult.Linear -> assertIs<OpenTheoryExecution.Satisfy>(result.result).result
        is SourceExecutionResult.Polynomial -> result.result.result
        is SourceExecutionResult.Transcendental -> result.result.result
        is SourceExecutionResult.Refuted -> OpenTheoryResult.Unsat(SolveStats.EMPTY)
        is SourceExecutionResult.Declined -> OpenTheoryResult.Unknown(result.reason, SolveStats.EMPTY)
        is SourceExecutionResult.Finite -> {
            val outcome = assertIs<FiniteSolveOutcome.Completed>(result.result.outcome)
            when (outcome.verdict) {
                FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                    OpenTheoryAssignment.Sampled(requireNotNull(outcome.bestSample ?: sample)), outcome.stats)
                FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(outcome.stats)
                else -> OpenTheoryResult.Unknown(
                    (result.result.nativeSourceResult as? SolveResult.Unknown)?.reason
                        ?: TerminationReason.RepresentationDeclined, outcome.stats)
            }
        }
        else -> error("unexpected SMT source result: $result")
    }
}

// Asserts how `script` solves, naming the stop reason of an inconclusive solve.
internal inline fun <reified R : OpenTheoryResult> assertSolves(
    script: String,
    params: BacktrackParams = BacktrackParams(randomSeed = 0L),
) {
    val result = admitSmt(script).solveThroughSetup(params)
    assertIs<R>(result, "termination reason: ${(result as? OpenTheoryResult.Unknown)?.reason}")
}

// Every term evaluates to true.
internal val trueModel: SmtSessionModel = object : SmtSessionModel {
    override fun render(): String = "((define-fun p () Bool true))"
    override fun evaluate(term: SExpr): String = "true"
}

internal data class RecordedSession(val replies: List<String>, val snapshots: List<String>)

// Runs `script` in a new session that answers each query with `check`, keeping the replies and the solved snapshots.
internal fun recordSession(script: String, check: (String) -> SmtSessionResult): RecordedSession {
    val replies = ArrayList<String>()
    val snapshots = ArrayList<String>()
    val session = SmtLibSession({
        snapshots += it
        check(it)
    }, replies::add)
    session.execute(SExprReader(script))
    return RecordedSession(replies, snapshots)
}

internal fun sessionReplies(script: String, check: (String) -> SmtSessionResult): List<String> =
    recordSession(script, check).replies
