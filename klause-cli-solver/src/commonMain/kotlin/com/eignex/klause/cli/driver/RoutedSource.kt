package com.eignex.klause.cli.driver

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.config.logRoute
import com.eignex.klause.cli.config.resolvedEngine
import com.eignex.klause.cli.config.routingCancellation
import com.eignex.klause.cli.config.routingPreparationCancellation
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.SourceSetup
import com.eignex.klause.solver.source.SourceSetupRequest
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl
import kotlin.time.TimeSource

@InternalKlauseApi
data class RoutedSource(
    val invocation: PreparedSourceInvocation,
    val lpStats: LpStats,
)

@InternalKlauseApi
fun RunContext.routeSource(
    onPrepared: (PreparedSourceInvocation) -> Unit = {},
    prepare: (SourceSetupRequest, (LpStats) -> Unit) -> PreparedSourceInvocation = SourceSetup::prepare,
    request: (ExecutionControl) -> SourceSetupRequest,
): RoutedSource {
    val start = TimeSource.Monotonic.markNow()
    var lpStats = LpStats()
    val invocation = routingPreparationCancellation().use { scope ->
        prepare(request(scope.control)) { lpStats = it }
    }
    onPrepared(invocation)
    logRoute(invocation, start.elapsedNow().inWholeMilliseconds)
    return RoutedSource(invocation, lpStats)
}

@InternalKlauseApi
fun RunContext.sourceRequest(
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

@InternalKlauseApi
fun RunContext.routeLinearSource(source: SourceAttachment): RoutedSource = routeSource { stop ->
    sourceRequest(source, stop, linearToleranceEnvelope = options.sourceOptions.linearToleranceEnvelope)
}
