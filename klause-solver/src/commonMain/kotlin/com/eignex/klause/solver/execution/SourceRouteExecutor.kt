package com.eignex.klause.solver.execution

import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.util.ExecutionControl

// Runs one kind of selected route. Each route package implements it; the dispatcher picks the implementation.
internal fun interface SourceRouteExecutor<in R : SourceProblemRoute> {
    fun execute(run: SourceRouteRun<R>): SourceExecutionResult
}

// One execution of a selected route. `witnesses` is set only for a route that validates its own candidates. `onScope`
// receives the stop a route adds to the request's own, and whether the claims of the run hold for the whole source: a
// finite solve with its own tolerance check, or a search under assumptions, decides only a part of it.
internal class SourceRouteRun<out R : SourceProblemRoute>(
    val route: R,
    val request: SourceExecutionRequest,
    val callbacks: SourceExecutionCallbacks,
    val witnesses: SourceWitnessPublication?,
    val onScope: ((ExecutionControl, Boolean) -> Unit)?,
) {
    val invocation: PreparedSourceInvocation get() = request.invocation

    fun <S : SourceProblemRoute> on(route: S): SourceRouteRun<S> =
        SourceRouteRun(route, request, callbacks, witnesses, onScope)
}
