package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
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
)

// Decides an SMT-LIB script directly in a lazy incremental session when eager clause recording
// outgrew its lowering budget, preserving a complete lazy route for snapshot and API callers.
internal fun deferredSmtSessionProblem(
    reduction: SmtReduction,
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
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
    val nativeSession = SmtDeferredSession(
        commands = withAssumptionsAsserted(reduction.commands),
        boolVarNames = boolVarNames,
        intVarNames = intVarNames,
        realVarNames = realVarNames,
        sourceBindings = sourceBindings,
        originalSource = originalSource,
        sourceChecks = reduction.checks,
        hasPolymorphicModel = reduction.polymorphicModel != null,
        semantics = semantics,
        embeddedObjectiveSense = sense,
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
) : SourceNativeSession {
    override fun solve(params: TheoryParams, optimize: Boolean, maximize: Boolean): OpenTheoryExecution {
        val stop = params.cancellation or params.timeout
        val nodeBudget = params.nodeBudget
        val script = smtSessionScript(commands)
        return SmtLiveSession(script, nodeBudget, idle = stop).use { live ->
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
                when (val built = witnessOf(current, stop)) {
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
            val stats = solveStatsOf(live.counts, timedOut = params.timeout())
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
            return WitnessBuild.Ready(SmtSessionWitness(captured.model, captured::under))
        }
        return try {
            val parts = captured.partsSnapshot()
            val retained = SmtRetainedValues(parts.captured, parts.freeSorts, parts.datatypes, stop, parts.authorities)
            val checked = try {
                sourceChecks.all { it.check(retained) }
            } catch (_: SmtSourceCheckingUnavailable) {
                false
            }
            if (!checked) return WitnessBuild.Rejected
            val declarations = sourceBindings.map { binding ->
                binding.declaration to binding.reconstruction.reconstruct(retained)
            }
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
            WitnessBuild.Ready(SmtSessionWitness(sourceModel) { control -> fixed.under(control) })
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
        if (witnessRejected) {
            return OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(null, null, TerminationReason.RepresentationDeclined, stats,
                    semantics = semantics),
                semantics,
            )
        }
        val descent = live.descent
            ?: return OpenTheoryExecution.Optimize(
                if (live.isRefuted) {
                    OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
                } else {
                    OpenTheoryOptimum.Bounded(null, null, stopReason(state, params, stop), stats,
                        semantics = semantics)
                },
                semantics,
            )
        val provedBest = descent.costs.lastOrNull()
        return when (descent.end) {
            SmtDescentEnd.Infeasible -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Infeasible(stats, semantics = semantics), semantics,
            )

            SmtDescentEnd.Optimal -> if (assignment != null && assignmentCost != null && assignmentCost == provedBest) {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Optimal(assignment, assignmentCost, stats, semantics = semantics), semantics,
                )
            } else {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(assignment, assignmentCost, stopReason(state, params, stop), stats,
                        semantics = semantics),
                    semantics,
                )
            }

            SmtDescentEnd.Unbounded -> if (assignment != null && assignmentCost != null) {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Unbounded(assignment, assignmentCost, stats, semantics = semantics), semantics,
                )
            } else {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(assignment, assignmentCost, stopReason(state, params, stop), stats,
                        semantics = semantics),
                    semantics,
                )
            }

            SmtDescentEnd.Unattained -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(assignment, assignmentCost, TerminationReason.BudgetExhausted, stats,
                    semantics = semantics),
                OpenEvidence(limitBound = descent.bound),
                semantics,
            )

            SmtDescentEnd.Exhausted, SmtDescentEnd.Stopped -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(assignment, assignmentCost, stopReason(state, params, stop), stats,
                    semantics = semantics),
                semantics,
            )
        }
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
            for ((name, id) in boolVarNames) {
                val term = backend.constantTerm(name) ?: continue
                if (term.sort == SmtTermSort.Bool) bools[id] = model.boolValue(term)
            }
            for ((name, id) in intVarNames) {
                val term = backend.constantTerm(name) ?: continue
                if (term.sort == SmtTermSort.Int) ints[id] = model.intValue(term)
            }
            for ((name, id) in realVarNames) {
                val term = backend.constantTerm(name) ?: continue
                if (term.sort == SmtTermSort.Real) reals[id] = SourceRealCoordinate.Rational(model.realValue(term))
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
