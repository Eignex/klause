package com.eignex.klause.solver.source

import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.LinearSourceVariable
import com.eignex.klause.ir.ProblemSettings
import com.eignex.klause.projection.FactorProjectionProviders
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.FiniteEngine
import com.eignex.klause.util.ExecutionControl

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
