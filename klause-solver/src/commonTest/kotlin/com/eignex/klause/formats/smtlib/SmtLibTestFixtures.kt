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
import com.eignex.klause.solver.execution.FiniteSolveCallbacks
import com.eignex.klause.solver.execution.FiniteSolveOutcome
import com.eignex.klause.solver.execution.FiniteSolveRequest
import com.eignex.klause.solver.execution.FiniteSolveVerdict
import com.eignex.klause.solver.execution.NativeEvidence
import com.eignex.klause.solver.execution.SourceExecutionCallbacks
import com.eignex.klause.solver.execution.SourceExecutionRequest
import com.eignex.klause.solver.execution.SourceFiniteControls
import com.eignex.klause.solver.execution.assertSatisfaction
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.pipeline.execute
import com.eignex.klause.solver.pipeline.source
import com.eignex.klause.solver.source.DeferredSourceOutcome
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.prepareSource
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

internal fun admitSmt(source: CharSource): SmtLibProblem = SmtLib.parse(source).admit()

internal fun admitSmt(
    openSource: () -> CharSource,
    semanticOverrides: SemanticOverrides = SemanticOverrides(),
): SmtLibProblem = SmtLib.parse(openSource, semanticOverrides = semanticOverrides).admit()

// Declares the space separated names, Booleans before integers before reals, and asserts every formula in turn.
internal fun admitAssertions(
    vararg assertions: String,
    bools: String = "",
    ints: String = "",
    reals: String = "",
): SmtLibProblem {
    fun declare(names: String, sort: String) =
        names.split(' ').filter { it.isNotEmpty() }.map { "(declare-const $it $sort)" }
    val declarations = declare(bools, "Bool") + declare(ints, "Int") + declare(reals, "Real")
    return admitSmt((declarations + assertions.map { "(assert $it)" }).joinToString("\n"))
}

internal fun SmtLibProblem.solveSource(): OpenTheoryResult =
    if (source.factorProblem != null) BacktrackSolver.source(model).solve(BacktrackParams(randomSeed = 0L))
    else solveThroughSetup()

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
    return when (val evidence = result.evidence) {
        is NativeEvidence.Open -> assertSatisfaction(result)
        is NativeEvidence.Finite -> {
            val outcome = assertIs<FiniteSolveOutcome.Completed>(evidence.result.outcome)
            when (outcome.verdict) {
                FiniteSolveVerdict.SAT -> OpenTheoryResult.Sat(
                    OpenTheoryAssignment.Sampled(requireNotNull(outcome.bestSample ?: sample)), outcome.stats)
                FiniteSolveVerdict.UNSAT -> OpenTheoryResult.Unsat(outcome.stats)
                else -> OpenTheoryResult.Unknown(
                    (evidence.result.evidence.nativeSourceResult as? SolveResult.Unknown)?.reason
                        ?: TerminationReason.RepresentationDeclined, outcome.stats)
            }
        }
        null -> result.reason?.let { OpenTheoryResult.Unknown(it, SolveStats.EMPTY) }
            ?: OpenTheoryResult.Unsat(SolveStats.EMPTY)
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

internal fun nativeReplies(script: String): List<String> {
    val replies = ArrayList<String>()
    SmtLibSession.forSnapshots(
        solve = { snapshot ->
            if (snapshot.isIncremental) {
                val problem = snapshot.parse().admit()
                when (val result = problem.solveSource()) {
                    is OpenTheoryResult.Sat -> SmtSessionResult(
                        "sat",
                        problem.reconstructSessionModel(result.assignment),
                    )
                    is OpenTheoryResult.Unsat -> SmtSessionResult("unsat")
                    is OpenTheoryResult.Unknown -> SmtSessionResult("unknown")
                }
            } else {
                error("snapshot fallback must not run for this script")
            }
        },
        respond = replies::add,
        persistent = true,
    ).use { it.execute(SExprReader(script)) }
    return replies
}
