package com.eignex.klause.solver.execution

import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.util.ExecutionControl

// One execution of a selected route. `witnesses` is set only for a route that validates its own candidates. `onScope`
// receives the stop a route adds to the request's own, and whether the claims of the run hold for the whole source: a
// finite solve with its own tolerance check, or a search under assumptions, decides only a part of it.
internal class SourceRouteRun(
    val request: SourceExecutionRequest,
    val callbacks: SourceExecutionCallbacks,
    val witnesses: SourceWitnessPublication?,
    val onScope: ((ExecutionControl, Boolean) -> Unit)?,
) {
    val invocation: PreparedSourceInvocation = request.invocation
}
