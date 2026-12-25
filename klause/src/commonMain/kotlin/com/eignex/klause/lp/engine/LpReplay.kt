package com.eignex.klause.lp.engine

import com.eignex.klause.util.ExecutionControl

private class PollBudgetCancellation(private val pollLimit: Int) : ExecutionControl() {
    private var polls = 0
    var cancelled: Boolean = false
        private set

    override fun isCancelled(): Boolean {
        if (pollLimit > 0 && ++polls >= pollLimit) cancelled = true
        return cancelled
    }
}

internal class LpExactReplayStep(
    val eventIndex: Int,
    val state: LpExactState,
    val accepted: Boolean,
    val result: CertifiedLpResult?,
    val metrics: LpSolveMetrics,
    val cancelled: Boolean = false,
)

internal class LpExactReplayReport(
    val label: String,
    val seed: Long,
    val steps: List<LpExactReplayStep>,
    val declinedEventIndex: Int? = null,
    val rowMetrics: LpScopedMetrics? = null,
)

internal object LpExactReplay {
    fun replay(capture: LpExactCapture, context: LpSolveContext = LpSolveContext.Production): LpExactReplayReport {
        preflight(capture)
        val settings = capture.settings
        val cancellation = PollBudgetCancellation(settings.cancellationPollLimit)
        val steps = ArrayList<LpExactReplayStep>()
        val solver = LpScopedSolver(
            capture.initialState,
            cancellation,
            context,
            settings.refactorUpdateLimit,
            settings.pivotLimit,
            settings.workLimit,
            settings.trackDegeneracy,
            capture.maxRetainedRows,
        )
        var declined: Int? = null
        solver.use {
            if (!solver.prepare()) {
                declined = -1
            } else {
                for ((index, event) in capture.events.withIndex()) {
                    val result = if (event is LpExactReplayEvent.Solve) solver.solve(event.warm) else null
                    val accepted = if (event is LpExactReplayEvent.Solve) result != null else solver.applyEdit(event)
                    steps += LpExactReplayStep(
                        index,
                        solver.state,
                        accepted,
                        result,
                        if (event is LpExactReplayEvent.Solve) solver.lastMetrics else LpSolveMetrics(),
                        cancellation.cancelled,
                    )
                    if (!accepted) {
                        declined = index
                        break
                    }
                }
            }
        }
        return LpExactReplayReport(settings.label, settings.seed, steps, declined, solver.metrics)
    }

    private fun preflight(capture: LpExactCapture) {
        capture.validateFormat()
        require(capture.settings.solverKind == LpReplaySolverKind.PERSISTENT && !capture.settings.componentSplit) {
            "exact replay requires the persistent solver without component splitting"
        }
        val trail = LpBoundTrail(capture.initialState)
        requireNotNull(trail.state.toWorkingModel()) { "initial exact replay model has no supported projection" }
        capture.events.forEachIndexed { index, event ->
            val accepted = when (event) {
                is LpExactReplayEvent.Push -> trail.push()

                is LpExactReplayEvent.Assert -> trail.assertBound(event.column, event.upper, event.side, event.witness)

                is LpExactReplayEvent.Pop -> trail.pop(event.targetDepth)

                is LpExactReplayEvent.Objective -> trail.replaceObjective(event.objective)

                is LpExactReplayEvent.Recenter -> trail.recenter(event.origins)

                is LpExactReplayEvent.Append ->
                    trail.state.model.m < capture.maxRetainedRows &&
                        trail.append(event.row, event.scoped)

                is LpExactReplayEvent.Deactivate -> trail.deactivate(event.id)

                is LpExactReplayEvent.Suspend -> trail.suspend(event.ids)

                is LpExactReplayEvent.Extend ->
                    event.rows.size <= capture.maxRetainedRows - trail.state.model.m &&
                        trail.append(event.columns, event.rows, event.scoped, permanentRows = event.permanentRows)

                is LpExactReplayEvent.Compact -> trail.compact()

                is LpExactReplayEvent.CompactColumns ->
                    trail.compact(LpLayoutRemap(trail.state.model.n, trail.state.rows, event.columns))

                is LpExactReplayEvent.Solve -> {
                    event.warm?.let { requireValidExactWarm(it, trail.state.model) }
                    true
                }
            }
            require(accepted) { "unsupported exact replay transition at event $index" }
            require(trail.state.canProjectWorkingModel()) { "exact replay event $index has no supported projection" }
        }
    }
}

private fun LpScopedSolver.applyEdit(event: LpExactReplayEvent): Boolean = when (event) {
    is LpExactReplayEvent.Push -> push()
    is LpExactReplayEvent.Assert -> assertBound(event.column, event.upper, event.side, event.witness)
    is LpExactReplayEvent.Pop -> pop(event.targetDepth)
    is LpExactReplayEvent.Objective -> replaceObjective(event.objective)
    is LpExactReplayEvent.Recenter -> recenter(event.origins)
    is LpExactReplayEvent.Append -> append(event.row, event.scoped)
    is LpExactReplayEvent.Deactivate -> deactivate(event.id)
    is LpExactReplayEvent.Suspend -> suspend(event.ids)
    is LpExactReplayEvent.Extend -> append(event.columns, event.rows, event.scoped, permanentRows = event.permanentRows)
    is LpExactReplayEvent.Compact -> compact()
    is LpExactReplayEvent.CompactColumns -> compact(LpLayoutRemap(state.model.n, state.rows, event.columns))
    is LpExactReplayEvent.Solve -> false
}

private fun requireValidExactWarm(basis: Basis, model: ExactLpModel) {
    val statuses = basis.status.map {
        when (it) {
            VarStatus.BASIC -> ExactLpStatus.BASIC
            VarStatus.AT_LOWER -> ExactLpStatus.AT_LOWER
            VarStatus.AT_UPPER -> ExactLpStatus.AT_UPPER
            VarStatus.FIXED -> ExactLpStatus.FIXED
            VarStatus.FREE -> ExactLpStatus.FREE
        }
    }
    require(ExactLpBasis(basis.basicVars.toList(), statuses).validFor(model)) { "invalid exact replay warm basis" }
}
