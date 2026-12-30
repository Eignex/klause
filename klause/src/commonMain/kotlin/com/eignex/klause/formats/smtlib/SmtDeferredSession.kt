package com.eignex.klause.formats.smtlib

import com.eignex.klause.ir.EffectiveSourceSemantics
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.ProblemSettings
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

// Decides an SMT-LIB script directly in a lazy incremental session when eager clause recording
// outgrew its lowering budget, preserving a complete lazy route for snapshot and API callers.
internal fun deferredSmtSessionProblem(
    commands: List<SExpr>,
    captured: SmtReduction,
    settings: ProblemSettings,
    semantics: EffectiveSourceSemantics,
    cancellation: ExecutionControl,
): SmtLibProblem {
    val boolVarNames = LinkedHashMap<String, Int>()
    val intVarNames = LinkedHashMap<String, Int>()
    val realVarNames = LinkedHashMap<String, Int>()
    for (declaration in captured.declarations) {
        cancellation.polynomialSourceCheckpoint(1)
        if (declaration.parameters.isNotEmpty()) continue
        when (declaration.result) {
            SmtSort.Bool -> if (declaration.name !in boolVarNames) boolVarNames[declaration.name] = boolVarNames.size
            SmtSort.Int -> if (declaration.name !in intVarNames) intVarNames[declaration.name] = intVarNames.size
            SmtSort.Real -> if (declaration.name !in realVarNames) realVarNames[declaration.name] = realVarNames.size
            else -> Unit
        }
    }
    val sense = embeddedSmtObjectiveSense(commands)
    val nativeSession = SmtDeferredSession(
        commands = withAssumptionsAsserted(commands),
        boolVarNames = boolVarNames,
        intVarNames = intVarNames,
        realVarNames = realVarNames,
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
        sourceBindings = captured.bindings,
        originalSource = captured.original?.let(::SmtSourceSnapshot),
    )
}

private class SmtDeferredSession(
    private val commands: List<SExpr>,
    private val boolVarNames: Map<String, Int>,
    private val intVarNames: Map<String, Int>,
    private val realVarNames: Map<String, Int>,
    override val semantics: EffectiveSourceSemantics,
    override val embeddedObjectiveSense: ObjectiveSense?,
) : SourceNativeSession {
    override fun solve(params: TheoryParams, optimize: Boolean, maximize: Boolean): OpenTheoryExecution {
        val stop = params.cancellation or params.timeout
        val nodeBudget = params.nodeBudget
        val script = smtSessionScript(commands)
        return SmtLiveSession(script, nodeBudget, idle = stop).use { live ->
            val spent = ExecutionControl {
                stop() ||
                    live.decisions >= params.maxDecisions ||
                    (params.openWorkLimit != Long.MAX_VALUE && live.nodeWork >= params.openWorkLimit) ||
                    nodeBudget?.exhausted() == true
            }
            var state = SmtLiveState.Paused
            while (state == SmtLiveState.Paused && !spent()) {
                state = live.advance(stop, cut = spent) { spent() }
            }
            val stats = solveStatsOf(live.counts, timedOut = params.timeout())
            val assignment = (live.result().model as? SmtCapturedModel)?.let { captured ->
                // Materialize model parts while the live backend is still open.
                captured.model
                assignmentOf(captured, live.backend, live.model)
            }
            if (optimize) {
                optimizeExecution(live, state, params, stop, stats, assignment)
            } else {
                satisfyExecution(live, state, params, stop, stats, assignment)
            }
        }
    }

    private fun satisfyExecution(
        live: SmtLiveSession,
        state: SmtLiveState,
        params: TheoryParams,
        stop: ExecutionControl,
        stats: SolveStats,
        assignment: OpenTheoryAssignment?,
    ): OpenTheoryExecution.Satisfy {
        val result = when {
            assignment != null -> OpenTheoryResult.Sat(assignment, stats, semantics)
            live.isRefuted -> OpenTheoryResult.Unsat(stats, semantics)
            else -> OpenTheoryResult.Unknown(stopReason(state, params, stop), stats, semantics)
        }
        return OpenTheoryExecution.Satisfy(result)
    }

    private fun optimizeExecution(
        live: SmtLiveSession,
        state: SmtLiveState,
        params: TheoryParams,
        stop: ExecutionControl,
        stats: SolveStats,
        assignment: OpenTheoryAssignment?,
    ): OpenTheoryExecution.Optimize {
        val descent = live.descent
            ?: return OpenTheoryExecution.Optimize(
                if (live.isRefuted) {
                    OpenTheoryOptimum.Infeasible(stats, semantics = semantics)
                } else {
                    OpenTheoryOptimum.Bounded(assignment, null, stopReason(state, params, stop), stats,
                        semantics = semantics)
                },
                semantics,
            )
        val bestCost = descent.costs.lastOrNull()
        return when (descent.end) {
            SmtDescentEnd.Infeasible -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Infeasible(stats, semantics = semantics), semantics,
            )

            SmtDescentEnd.Optimal -> if (assignment != null && bestCost != null) {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Optimal(assignment, bestCost, stats, semantics = semantics), semantics,
                )
            } else {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(assignment, bestCost, stopReason(state, params, stop), stats,
                        semantics = semantics),
                    semantics,
                )
            }

            SmtDescentEnd.Unbounded -> if (assignment != null && bestCost != null) {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Unbounded(assignment, bestCost, stats, semantics = semantics), semantics,
                )
            } else {
                OpenTheoryExecution.Optimize(
                    OpenTheoryOptimum.Bounded(assignment, bestCost, stopReason(state, params, stop), stats,
                        semantics = semantics),
                    semantics,
                )
            }

            SmtDescentEnd.Unattained -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(assignment, bestCost, TerminationReason.BudgetExhausted, stats,
                    semantics = semantics),
                OpenEvidence(limitBound = descent.bound),
                semantics,
            )

            SmtDescentEnd.Exhausted, SmtDescentEnd.Stopped -> OpenTheoryExecution.Optimize(
                OpenTheoryOptimum.Bounded(assignment, bestCost, stopReason(state, params, stop), stats,
                    semantics = semantics),
                semantics,
            )
        }
    }

    private fun assignmentOf(
        captured: SmtCapturedModel,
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
        return NativeSessionAssignment(captured, SourceCoordinateWitness(bools, ints, reals))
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
