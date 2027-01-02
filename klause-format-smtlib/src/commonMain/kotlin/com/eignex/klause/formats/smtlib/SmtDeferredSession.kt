package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.ir.SemanticRational
import com.eignex.klause.lowering.PolynomialSourceInterrupted
import com.eignex.klause.lowering.polynomialSourceCheckpoint
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.open.NativeSessionAssignment
import com.eignex.klause.solver.open.OpenEvidence
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryOptimum
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.SourceCoordinateWitness
import com.eignex.klause.solver.open.SourceRealCoordinate
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceNativeSession
import com.eignex.klause.stats.RunStats
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.smt.SmtCheckCounts
import com.eignex.klause.theory.smt.SmtDescentEnd
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
import com.eignex.kumulant.stat.summary.SumResult
import com.eignex.util.numbers.BIG_ZERO
import com.eignex.util.numbers.BigFraction
import kotlin.coroutines.cancellation.CancellationException

// Format-owned model payload carried inside [NativeSessionAssignment].
internal class SmtSessionWitness(
    val model: SmtSourceModel,
    val sessionModel: (ExecutionControl) -> SmtSessionModel,
    val values: (ExecutionControl) -> SmtModelValues,
)

// Decides an SMT-LIB script directly in a lazy incremental session when eager clause recording
// outgrew its lowering budget, preserving a complete lazy route for snapshot and API callers.
internal fun deferredSmtSessionProblem(
    reduction: SmtReduction,
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
    opened: SmtLiveSession? = null,
): SmtLibProblem {
    val boolVarNames = LinkedHashMap<String, Int>()
    val intVarNames = LinkedHashMap<String, Int>()
    val realVarNames = LinkedHashMap<String, Int>()
    for (declaration in reduction.declarations) {
        cancellation.polynomialSourceCheckpoint(1)
        if (declaration.parameters.isNotEmpty()) continue
        when (declaration.result) {
            SmtSort.Bool -> if (declaration.name !in boolVarNames) boolVarNames[declaration.name] = boolVarNames.size
            SmtSort.Int -> if (declaration.name !in intVarNames) intVarNames[declaration.name] = intVarNames.size
            SmtSort.Real -> if (declaration.name !in realVarNames) realVarNames[declaration.name] = realVarNames.size
            else -> Unit
        }
    }
    val sense = embeddedSmtObjectiveSense(reduction.commands)
    val sourceBindings = reduction.polymorphicModel?.bindings(reduction.bindings) ?: reduction.bindings
    val originalSource = reduction.original?.let { SmtSourceSnapshot(it, reduction.polymorphicModel) }
    val boundAssertions = declarationBoundAssertions(intVarNames.keys, realVarNames.keys, semantics)
    val sessionCommands = withDeclarationBounds(withAssumptionsAsserted(reduction.commands), boundAssertions)
    val nativeSession = SmtDeferredSession(
        commands = sessionCommands,
        boolVarNames = boolVarNames,
        intVarNames = intVarNames,
        realVarNames = realVarNames,
        sourceBindings = sourceBindings,
        originalSource = originalSource,
        sourceChecks = reduction.checks,
        hasPolymorphicModel = reduction.polymorphicModel != null,
        semantics = semantics,
        embeddedObjectiveSense = sense,
        opened = opened?.takeIf {
            boundAssertions.isEmpty() && reduction.polymorphicModel == null && it.isResumable
        },
    )
    return SmtLibProblem(
        source = SourceAttachment(nativeSession, settings),
        objective = null,
        intVarNames = intVarNames,
        boolVarNames = boolVarNames,
        realVarNames = realVarNames,
        sense = sense ?: ObjectiveSense.MINIMIZE,
        sourceBindings = sourceBindings,
        originalSource = originalSource,
        sourceChecks = reduction.checks,
    )
}

internal class SmtDeferredSession(
    private val commands: List<SExpr>,
    private val boolVarNames: Map<String, Int>,
    private val intVarNames: Map<String, Int>,
    private val realVarNames: Map<String, Int>,
    private val sourceBindings: List<SmtSourceBinding>,
    private val originalSource: SmtSourceSnapshot?,
    private val sourceChecks: List<SmtSourceCheck>,
    private val hasPolymorphicModel: Boolean,
    override val semantics: EffectiveSourceSemantics,
    override val embeddedObjectiveSense: ObjectiveSense?,
    private val opened: SmtLiveSession? = null,
) : SourceNativeSession {
    override fun solve(params: TheoryParams, optimize: Boolean, maximize: Boolean): OpenTheoryExecution {
        val stop = params.cancellation or params.timeout
        val nodeBudget = params.nodeBudget
        val script = SmtSessionScript { commands }
        val session = opened?.takeIf { it.claim() } ?: SmtLiveSession(script, nodeBudget, idle = stop)
        val countsBefore = if (session === opened) session.counts else SmtCheckCounts()
        return session.use { live ->
            val cut = ExecutionControl {
                stop() ||
                    (params.openWorkLimit != Long.MAX_VALUE && live.nodeWork >= params.openWorkLimit) ||
                    nodeBudget?.exhausted() == true
            }
            // Enforce maxDecisions only after lowering so root propagation and refutation still run at 0 decisions.
            val pause = { cut() || (live.isLowered && live.decisions >= params.maxDecisions) }
            var state = SmtLiveState.Paused
            var lastCaptured: SmtCapturedModel? = null
            var lastAssignment: OpenTheoryAssignment? = null
            var lastCost: BigFraction? = null
            var witnessRejected = false
            fun captureLatest() {
                val current = live.result().model as? SmtCapturedModel ?: return
                if (current === lastCaptured) return
                lastCaptured = current
                val witnessStop = if (live === opened && live.isSettled) params.timeout else stop
                when (val built = witnessOf(current, witnessStop)) {
                    is WitnessBuild.Ready -> {
                        lastAssignment = assignmentOf(built.witness, live.backend, live.model)
                        lastCost = live.descent?.costs?.lastOrNull()
                        witnessRejected = false
                    }
                    WitnessBuild.Rejected -> witnessRejected = true
                    WitnessBuild.Interrupted -> Unit
                }
            }
            if (!cut()) {
                do {
                    state = live.advance(stop, cut = cut, pause = pause)
                    captureLatest()
                } while (state == SmtLiveState.Paused && !pause())
            }
            captureLatest()
            val stats = solveStatsOf(live.counts - countsBefore, timedOut = params.timeout())
            if (optimize) {
                optimizeExecution(live, state, witnessRejected, params, stop, stats, lastAssignment, lastCost)
            } else {
                satisfyExecution(live, state, witnessRejected, params, stop, stats, lastAssignment)
            }
        }
    }

    private sealed interface WitnessBuild {
        class Ready(val witness: SmtSessionWitness) : WitnessBuild
        data object Rejected : WitnessBuild
        data object Interrupted : WitnessBuild
    }

    private fun witnessOf(captured: SmtCapturedModel, stop: ExecutionControl): WitnessBuild {
        if (!hasPolymorphicModel && sourceChecks.isEmpty()) {
            // Materialize model parts while the live backend is still open.
            return WitnessBuild.Ready(SmtSessionWitness(captured.model, captured::under, captured::values))
        }
        return try {
            val parts = captured.partsSnapshot()
            val raw = SmtRetainedValues(parts.captured, parts.freeSorts, parts.datatypes, stop, parts.authorities)
            val checked = try {
                sourceChecks.all { it.check(raw) }
            } catch (_: SmtSourceCheckingUnavailable) {
                false
            }
            if (!checked) return WitnessBuild.Rejected
            val updated = LinkedHashMap(parts.captured)
            val declarations = sourceBindings.map { binding ->
                val value = if (binding.reconstruction is SmtReconstruction.Scalar) raw.value(binding.key)
                else binding.reconstruction.reconstruct(raw)
                updated[smtSymbol(binding.key)] = value
                binding.declaration to value
            }
            val retained = SmtRetainedValues(updated, parts.freeSorts, parts.datatypes, stop, parts.authorities)
            val sourceModel = SmtSourceModel(declarations)
            val original = originalSource?.typed?.commands.orEmpty()
            val normalized = normalizeSmtSourceCommands(original, SmtLibScope(stop), stop)
            val fixed = SmtFixedModel(
                normalized,
                sourceModel,
                retained,
                stop,
                originalSource,
                allowSolverSymbols = true,
            )
            WitnessBuild.Ready(SmtSessionWitness(sourceModel, fixed::under, retained::under))
        } catch (_: CancellationException) {
            WitnessBuild.Interrupted
        } catch (_: PolynomialSourceInterrupted) {
            WitnessBuild.Interrupted
        }
    }

    private fun satisfyExecution(
        live: SmtLiveSession,
        state: SmtLiveState,
        witnessRejected: Boolean,
        params: TheoryParams,
        stop: ExecutionControl,
        stats: SolveStats,
        assignment: OpenTheoryAssignment?,
    ): OpenTheoryExecution.Satisfy {
        val result = when {
            assignment != null -> OpenTheoryResult.Sat(assignment, stats, semantics)
            witnessRejected -> OpenTheoryResult.Unknown(TerminationReason.RepresentationDeclined, stats, semantics)
            live.isRefuted -> OpenTheoryResult.Unsat(stats, semantics)
            else -> OpenTheoryResult.Unknown(stopReason(state, params, stop), stats, semantics)
        }
        return OpenTheoryExecution.Satisfy(result)
    }

    private fun optimizeExecution(
        live: SmtLiveSession,
        state: SmtLiveState,
        witnessRejected: Boolean,
        params: TheoryParams,
        stop: ExecutionControl,
        stats: SolveStats,
        assignment: OpenTheoryAssignment?,
        assignmentCost: BigFraction?,
    ): OpenTheoryExecution.Optimize {
        val reason = stopReason(state, params, stop)
        fun bounded(why: TerminationReason) =
            OpenTheoryOptimum.Bounded(assignment, assignmentCost, why, stats, semantics = semantics)

        val descent = live.descent
        val end = descent?.end ?: if (live.isRefuted) SmtDescentEnd.Infeasible else SmtDescentEnd.Stopped
        val result = when {
            witnessRejected -> OpenTheoryOptimum.Bounded(
                null, null, TerminationReason.RepresentationDeclined, stats, semantics = semantics,
            )
            end == SmtDescentEnd.Infeasible -> OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
            end == SmtDescentEnd.Unattained -> bounded(TerminationReason.BudgetExhausted)
            assignment == null || assignmentCost == null -> bounded(reason)
            end == SmtDescentEnd.Optimal && assignmentCost == descent?.costs?.lastOrNull() ->
                OpenTheoryOptimum.Optimal(assignment, assignmentCost, stats, semantics = semantics)
            end == SmtDescentEnd.Unbounded ->
                OpenTheoryOptimum.Unbounded(assignment, assignmentCost, stats, semantics = semantics)
            else -> bounded(reason)
        }
        val limit = descent?.bound.takeIf { end == SmtDescentEnd.Unattained && !witnessRejected }
        return OpenTheoryExecution.Optimize(result, OpenEvidence(limitBound = limit), semantics)
    }

    private fun assignmentOf(
        witness: SmtSessionWitness,
        backend: SmtLibIncrementalBackend?,
        model: SmtTermModel?,
    ): OpenTheoryAssignment {
        val bools = BooleanArray(boolVarNames.size)
        val ints = Array(intVarNames.size) { BIG_ZERO }
        val reals = MutableList<SourceRealCoordinate>(realVarNames.size) {
            SourceRealCoordinate.Rational(BigFraction.ZERO)
        }
        if (backend != null && model != null) {
            backend.forEachValue(boolVarNames, SmtTermSort.Bool, model::boolValue) { id, value -> bools[id] = value }
            backend.forEachValue(intVarNames, SmtTermSort.Int, model::intValue) { id, value -> ints[id] = value }
            backend.forEachValue(realVarNames, SmtTermSort.Real, model::realValue) { id, value ->
                reals[id] = SourceRealCoordinate.Rational(value)
            }
        }
        return NativeSessionAssignment(witness, SourceCoordinateWitness(bools, ints, reals))
    }

    private fun stopReason(
        state: SmtLiveState,
        params: TheoryParams,
        stop: ExecutionControl,
    ): TerminationReason = when {
        state == SmtLiveState.Declined -> TerminationReason.RepresentationDeclined
        params.timeout() || stop.deadline()?.hasPassedNow() == true -> TerminationReason.Timeout
        stop() -> TerminationReason.Cancelled
        else -> TerminationReason.BudgetExhausted
    }

    private fun solveStatsOf(counts: SmtCheckCounts, timedOut: Boolean): SolveStats = SolveStats(
        run = RunStats(backend = "smt-term-session", timedOut = timedOut),
        search = SearchStats(
            nodes = SumResult(counts.decisions.toDouble()),
            fails = SumResult(counts.conflicts.toDouble()),
            restarts = SumResult(counts.restarts.toDouble()),
            learnedClauses = SumResult(counts.learned.toDouble()),
        ),
    )
}

private fun declarationBoundAssertions(
    intNames: Set<String>,
    realNames: Set<String>,
    semantics: EffectiveSourceSemantics,
): List<SExpr> = buildList {
    semantics.effective.undeclaredIntegers?.let { intBounds ->
        val lo = intBounds.lower?.let(::smtLongExpr)
        val hi = intBounds.upper?.let(::smtLongExpr)
        if (lo != null || hi != null) {
            for (name in intNames) {
                val atom = SExpr.Atom(name)
                if (lo != null) add(smtForm("assert", smtForm(">=", atom, lo)))
                if (hi != null) add(smtForm("assert", smtForm("<=", atom, hi)))
            }
        }
    }
    semantics.effective.undeclaredReals?.let { realBounds ->
        val lo = realBounds.lower?.let(::smtRationalExpr)
        val hi = realBounds.upper?.let(::smtRationalExpr)
        if (lo != null || hi != null) {
            for (name in realNames) {
                val atom = SExpr.Atom(name)
                if (lo != null) add(smtForm("assert", smtForm(">=", atom, lo)))
                if (hi != null) add(smtForm("assert", smtForm("<=", atom, hi)))
            }
        }
    }
}

private fun withDeclarationBounds(commands: List<SExpr>, bounds: List<SExpr>): List<SExpr> {
    if (bounds.isEmpty()) return commands
    val insertAt = commands.indexOfFirst {
        (it as? SExpr.SList)?.headText in setOf("check-sat", "get-model", "get-objectives", "exit")
    }
    if (insertAt < 0) return commands + bounds
    return buildList(commands.size + bounds.size) {
        addAll(commands.subList(0, insertAt))
        addAll(bounds)
        addAll(commands.subList(insertAt, commands.size))
    }
}

private fun smtLongExpr(value: Long): SExpr =
    if (value < 0L) smtForm("-", SExpr.Atom(value.toString().removePrefix("-"))) else SExpr.Atom(value.toString())

private fun smtRationalExpr(value: SemanticRational): SExpr {
    val text = value.numerator.toString()
    val numerator = if (text.startsWith('-')) {
        smtForm("-", SExpr.Atom(text.substring(1)))
    } else {
        SExpr.Atom(text)
    }
    return smtForm("/", numerator, SExpr.Atom(value.denominator.toString()))
}
