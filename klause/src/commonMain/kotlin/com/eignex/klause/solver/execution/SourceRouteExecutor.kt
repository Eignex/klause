package com.eignex.klause.solver.execution

import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.util.ExecutionControl

// Runs one kind of selected route. Each route package implements it; the dispatcher picks the implementation.
internal fun interface SourceRouteExecutor<in R : SourceProblemRoute> {
    fun execute(run: SourceRouteRun<R>): SourceExecutionResult
}

// One execution of a selected route. `witnesses` is set only for a route that validates its own candidates, and
// `onScope` receives the stop of a finite solve and whether that solve runs without its own tolerance check.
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
