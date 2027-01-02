package com.eignex.klause.solver.source
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.portfolio.hasFiniteIntegerRanges
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.solver.plan.ProblemPipeline
import com.eignex.klause.solver.plan.componentPlan
import com.eignex.klause.solver.plan.default
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.source.SourceAttachment
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl

// The pipeline that owns this model as its frontend declared it, before any source bound is closed.
internal fun Problem.sourceRoute(): ProblemPipeline =
    componentPlan(preferFinite = hasFiniteIntegerRanges()).theoryPipeline

internal fun prepareSource(
    source: SourceAttachment,
    operation: ExecutionOperation = ExecutionOperation.SATISFY,
    engine: FiniteEngine = FiniteEngine.BACKTRACK,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    providers: FactorProjectionProviders = source.providers,
    cancellation: ExecutionControl = ExecutionControl.Never,
    boundCancellation: ExecutionControl = cancellation,
): PreparedSourceInvocation = SourceSetup.prepare(
    SourceSetupRequest(
        source, operation, engine, objective, maximize, providers, cancellation, boundCancellation,
    ),
)

internal fun prepareSource(
    source: LinearSourceProblem,
    operation: ExecutionOperation = ExecutionOperation.SATISFY,
    engine: FiniteEngine = FiniteEngine.BACKTRACK,
    maximize: Boolean = false,
    cancellation: ExecutionControl = ExecutionControl.Never,
): PreparedSourceInvocation = prepareSource(
    SourceAttachment(source, ProblemSettings()), operation, engine, maximize = maximize, cancellation = cancellation,
)

// A rational linear source over one unbounded integer column, without a row.
internal fun freeIntegerSource() = SourceAttachment(
    LinearSourceProblem(listOf(LinearSourceVariable("x", true)), emptyList()), ProblemSettings(),
)

// Routes the factor model as a mixed-engine invocation would, without executing it.
internal fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
): SourceProblemRoute = preparedRoute(objective, maximize, boundCancellation, boundCancellation)

internal fun Problem.pipelineRoute(
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    onLpStats: (LpStats) -> Unit,
): SourceProblemRoute = preparedRoute(
    objective,
    maximize,
    boundCancellation,
    boundCancellation,
    onLpStats = onLpStats,
)

internal fun Problem.pipelineRoute(
    providers: FactorProjectionProviders,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    boundCancellation: ExecutionControl = ExecutionControl.Never,
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute = preparedRoute(
    objective,
    maximize,
    boundCancellation,
    boundCancellation,
    providers,
    onLpStats,
)

internal fun Problem.pipelineRoute(
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    objective: LinearObjective? = null,
    maximize: Boolean = false,
    providers: FactorProjectionProviders = (this as? BakedProblem)?.projectionProviders
        ?: FactorProjectionProviders.default(),
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute = preparedRoute(
    objective,
    maximize,
    boundCancellation,
    preparationCancellation,
    providers,
    onLpStats,
)

private fun Problem.preparedRoute(
    objective: LinearObjective?,
    maximize: Boolean,
    boundCancellation: ExecutionControl,
    preparationCancellation: ExecutionControl,
    providers: FactorProjectionProviders? = null,
    onLpStats: ((LpStats) -> Unit)? = null,
): SourceProblemRoute {
    val source = SourceAttachment(this)
    val request = SourceSetupRequest(
        source,
        if (objective == null) ExecutionOperation.SATISFY else ExecutionOperation.OPTIMIZE,
        FiniteEngine.MIXED,
        objective,
        maximize,
        providers ?: source.providers,
        preparationCancellation,
        boundCancellation,
    )
    return if (onLpStats == null) {
        SourceSetup.prepare(request).route
    } else {
        SourceSetup.prepare(request, onLpStats).route
    }
}
