package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceAttachment
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeMark
import kotlin.time.TimeSource

// `started` is where the reported solve time counts from.
internal data class RoutedSource(
    val invocation: PreparedSourceInvocation,
    val lpStats: LpStats,
    val started: TimeMark,
)

internal fun RunContext.routeSource(
    start: TimeMark = TimeSource.Monotonic.markNow(),
    onPrepared: (PreparedSourceInvocation) -> Unit = {},
    prepare: (SourceSetupRequest, (LpStats) -> Unit) -> PreparedSourceInvocation = SourceSetup::prepare,
    request: (ExecutionControl) -> SourceSetupRequest,
): RoutedSource {
    var lpStats = LpStats()
    val invocation = routingPreparationCancellation().use { scope ->
        prepare(request(scope.control)) { lpStats = it }
    }
    onPrepared(invocation)
    logRoute(invocation.route, start.elapsedNow().inWholeMilliseconds)
    return RoutedSource(invocation, lpStats, start)
}

internal fun RunContext.sourceRequest(
    source: SourceAttachment,
    stop: ExecutionControl,
    objective: LinearObjective? = null,
    maximize: Boolean = source.embeddedObjectiveSense == ObjectiveSense.MAXIMIZE,
    linearToleranceEnvelope: Boolean = false,
): SourceSetupRequest {
    val operation = when {
        objective != null || source.embeddedObjectiveSense != null -> ExecutionOperation.OPTIMIZE
        options.enumerate -> ExecutionOperation.ENUMERATE
        else -> ExecutionOperation.SATISFY
    }
    return SourceSetupRequest(
        source, operation, resolvedEngine(), objective, maximize,
        cancellation = stop,
        boundCancellation = routingCancellation(),
        linearToleranceEnvelope = linearToleranceEnvelope,
    )
}

internal fun RunContext.routeLinearSource(
    source: SourceAttachment,
    start: TimeMark = TimeSource.Monotonic.markNow(),
): RoutedSource = routeSource(start) { stop ->
    sourceRequest(source, stop, linearToleranceEnvelope = options.sourceOptions.linearToleranceEnvelope)
}
