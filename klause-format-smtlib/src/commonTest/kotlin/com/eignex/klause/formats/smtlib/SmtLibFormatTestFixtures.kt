package com.eignex.klause.formats.smtlib

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_HI
import com.eignex.klause.config.DEFAULT_UNBOUNDED_INT_LO
import com.eignex.klause.config.KlauseConfig
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticOverrides
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.AttachedSourceFormula
import com.eignex.klause.solver.source.DeferredSourceOutcome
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

internal fun SmtLibProblem.solveSource(): OpenTheoryResult {
    (source.formula as? AttachedSourceFormula.Session)?.session?.let { session ->
        return (session.solve(TheoryParams(randomSeed = 0L), optimize = false, maximize = false)
            as OpenTheoryExecution.Satisfy).result
    }
    return when (val result = BacktrackSolver(model.bake()).solve(BacktrackParams(randomSeed = 0L))) {
        is SolveResult.Sat -> OpenTheoryResult.Sat(OpenTheoryAssignment.Sampled(result.assignment), result.stats)
        is SolveResult.Unsat -> OpenTheoryResult.Unsat(result.stats)
        is SolveResult.Unknown -> OpenTheoryResult.Unknown(result.reason, result.stats)
    }
}

internal fun SmtLibProblem.satisfyingAssignment(message: String? = null): OpenTheoryAssignment =
    assertIs<OpenTheoryResult.Sat>(solveSource(), message).assignment

internal object SmtLibPolynomial {
    fun parse(text: String, cancellation: ExecutionControl = ExecutionControl.Never): SmtLibPolynomialProblem =
        parseSmtPolynomial(text, cancellation)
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
