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
import com.eignex.klause.stats.SolveStats
import com.eignex.klause.theory.smt.SmtDescentEnd
import com.eignex.klause.theory.smt.SmtTermModel
import com.eignex.klause.theory.smt.SmtTermSort
import com.eignex.klause.util.ExecutionControl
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
internal class SmtDeferredSession(
    reduction: SmtReduction,
    override val semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
) : SourceNativeSession {
    private val boolVarNames = LinkedHashMap<String, Int>()
    private val intVarNames = LinkedHashMap<String, Int>()
    private val realVarNames = LinkedHashMap<String, Int>()

    init {
        for (declaration in reduction.declarations) {
            cancellation.polynomialSourceCheckpoint(1)
            if (declaration.parameters.isNotEmpty()) continue
            val columns = when (declaration.result) {
                SmtSort.Bool -> boolVarNames
                SmtSort.Int -> intVarNames
                SmtSort.Real -> realVarNames
                else -> continue
            }
            if (declaration.name !in columns) columns[declaration.name] = columns.size
        }
    }

    override val embeddedObjectiveSense = embeddedSmtObjectiveSense(reduction.commands)
    private val sourceBindings = reduction.sourceBindings
    private val originalSource = reduction.originalSource
    private val commands = withAssumptionsAsserted(reduction.commands)
    private val sourceChecks = reduction.checks
    private val hasPolymorphicModel = reduction.polymorphicModel != null

    fun problem(settings: ProblemSettings): SmtLibProblem = SmtLibProblem(
        source = SourceAttachment(this, settings),
        objective = null,
        intVarNames = intVarNames,
        boolVarNames = boolVarNames,
        realVarNames = realVarNames,
        sense = embeddedObjectiveSense ?: ObjectiveSense.MINIMIZE,
        sourceBindings = sourceBindings,
        originalSource = originalSource,
        sourceChecks = sourceChecks,
    )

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
            var lastAssignment: OpenTheoryAssignment? = null
            var lastCost: BigFraction? = null
            var witnessRejected = false
            val state = if (cut()) SmtLiveState.Paused else live.drive(stop, cut, pause) { current ->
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
            val stats = live.counts.solveStats(RunStats(backend = "smt-term-session", timedOut = params.timeout()))
            if (optimize) {
                val reason = stopReason(state, params, stop)
                optimizeExecution(live, witnessRejected, reason, stats, lastAssignment, lastCost)
            } else {
                val assignment = lastAssignment
                val result = when {
                    assignment != null -> OpenTheoryResult.Sat(assignment, stats, semantics)
                    witnessRejected -> OpenTheoryResult.Unknown(
                        TerminationReason.RepresentationDeclined, stats, semantics,
                    )
                    live.isRefuted -> OpenTheoryResult.Unsat(stats, semantics)
                    else -> OpenTheoryResult.Unknown(stopReason(state, params, stop), stats, semantics)
                }
                OpenTheoryExecution.Satisfy(result)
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
            val fixed = retained.fixedModel(sourceModel, originalSource, allowSolverSymbols = true)
            WitnessBuild.Ready(SmtSessionWitness(sourceModel) { control -> fixed.under(control) })
        } catch (_: CancellationException) {
            WitnessBuild.Interrupted
        } catch (_: PolynomialSourceInterrupted) {
            WitnessBuild.Interrupted
        }
    }

    private fun optimizeExecution(
        live: SmtLiveSession,
        witnessRejected: Boolean,
        reason: TerminationReason,
        stats: SolveStats,
        assignment: OpenTheoryAssignment?,
        assignmentCost: BigFraction?,
    ): OpenTheoryExecution.Optimize {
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
}
