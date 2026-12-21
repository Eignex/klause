package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.formats.MipFunctionSource
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.LinearSourceProblem
import com.eignex.klause.ir.ObjectiveSense
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.QuadraticObjectiveSpec
import com.eignex.klause.ir.QuadraticSourceProblem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.PreparedSourceInvocation
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionKind
import com.eignex.klause.solver.pipeline.SourceProblemRoute
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.SourceSetupRequest
import com.eignex.klause.solver.pipeline.executionKind
import com.eignex.klause.solver.pipeline.sourceObjective
import com.eignex.klause.solver.result.LpStats
import com.eignex.util.numbers.BigFraction
import kotlin.time.TimeSource

internal fun sourceSolvable(
    problem: Problem,
    minimizedObjective: LinearObjective?,
    maximize: Boolean,
    context: RunContext,
    render: (Sample) -> String,
    renderOpen: (OpenTheoryAssignment) -> String,
    definedVars: IntArray = IntArray(0),
    boolFolds: List<BoolFoldDefinition> = emptyList(),
    definitionHints: List<DefinitionHint> = emptyList(),
    searchHints: SearchHints? = null,
): Solvable {
    val operation = when {
        minimizedObjective != null -> ExecutionOperation.OPTIMIZE
        context.options.allSolutions || (context.options.solutionCap ?: 1L) > 1L -> ExecutionOperation.ENUMERATE
        else -> ExecutionOperation.SATISFY
    }
    val start = TimeSource.Monotonic.markNow()
    var lpStats = LpStats()
    val invocation = context.routingPreparationCancellation().use { scope ->
        val stop = scope.control
        SourceSetup.prepare(
            SourceSetupRequest(
                if (definedVars.isEmpty() && boolFolds.isEmpty()) {
                    SourceAttachment(problem, definitionHints, searchHints)
                } else {
                    SourceAttachment(problem, definedVars, boolFolds, definitionHints, searchHints)
                },
                operation,
                context.resolvedEngine(),
                objective = if (maximize) minimizedObjective?.negated() else minimizedObjective,
                maximize = maximize,
                cancellation = stop,
                boundCancellation = context.routingCancellation(),
            ),
            onLpStats = { lpStats = it },
        )
    }
    val elapsed = start.elapsedNow().inWholeMilliseconds
    context.logRoute(invocation.route, elapsed)
    return preparedSourceSolvable(
        invocation,
        render,
        renderOpen,
        lpStats,
        elapsed,
    )
}

internal fun attachedSourceSolvable(
    source: SourceAttachment,
    context: RunContext,
    render: (OpenTheoryAssignment) -> String,
    admissionElapsedMs: Long,
    quadraticObjective: QuadraticObjectiveSpec? = null,
    sense: ObjectiveSense = source.embeddedObjectiveSense ?: ObjectiveSense.MINIMIZE,
    objective: LinearObjective? = null,
    renderFinite: (Sample) -> String = { error("source requires its exact coordinate renderer") },
    exactObjectiveValue: ((Sample) -> BigFraction)? = null,
): Solvable {
    val start = TimeSource.Monotonic.markNow()
    var lpStats = LpStats()
    val invocation = context.routingPreparationCancellation().use { scope ->
        val stop = scope.control
        val request = if (quadraticObjective != null) {
            SourceSetupRequest(
                source,
                context.resolvedEngine(),
                quadraticObjective,
                sense,
                cancellation = stop,
                boundCancellation = context.routingCancellation(),
            )
        } else {
            val operation = when {
                objective != null || source.embeddedObjectiveSense != null -> ExecutionOperation.OPTIMIZE
                context.options.allSolutions || (context.options.solutionCap ?: 1L) > 1L -> ExecutionOperation.ENUMERATE
                else -> ExecutionOperation.SATISFY
            }
            SourceSetupRequest(
                source,
                operation,
                context.resolvedEngine(),
                objective = objective,
                maximize = sense == ObjectiveSense.MAXIMIZE,
                cancellation = stop,
                boundCancellation = context.routingCancellation(),
            )
        }
        SourceSetup.prepare(request) { lpStats = it }
    }
    val elapsed = start.elapsedNow().inWholeMilliseconds
    context.logRoute(invocation.route, elapsed)
    if (invocation.route is SourceProblemRoute.Finite) {
        val resolvedObjective = objective ?: invocation.sourceObjective
        return Solvable(
            finite = invocation.finiteShape(),
            render = renderFinite,
            objectiveValue = resolvedObjective?.let { linear -> { sample -> linear.evaluateLong(sample) } },
            continuousObjectiveValue = resolvedObjective?.takeIf { linear ->
                linear.realCoefficients.any { it != 0.0 }
            }?.let { linear -> { sample -> linear.evaluate(sample) } },
            routingLpStats = lpStats,
            routingElapsedMs = admissionElapsedMs + elapsed,
            exactObjectiveValue = exactObjectiveValue ?: invocation.exactObjectiveValue,
        )
    }
    return preparedSourceSolvable(
        invocation,
        renderFinite,
        render,
        routingLpStats = lpStats,
        routingElapsedMs = admissionElapsedMs + elapsed,
    )
}

internal fun linearSourceSolvable(
    source: SourceAttachment,
    context: RunContext,
    render: (com.eignex.klause.solver.validation.LinearSourceWitness) -> String,
    admissionElapsedMs: Long = 0L,
): Solvable {
    require(source.originalSource is LinearSourceProblem || source.originalSource is QuadraticSourceProblem)
    val start = TimeSource.Monotonic.markNow()
    val operation = when {
        source.embeddedObjectiveSense != null -> ExecutionOperation.OPTIMIZE
        context.options.allSolutions || (context.options.solutionCap ?: 1L) > 1L -> ExecutionOperation.ENUMERATE
        else -> ExecutionOperation.SATISFY
    }
    var lpStats = LpStats()
    val invocation = context.routingPreparationCancellation().use { scope ->
        val stop = scope.control
        val request = SourceSetupRequest(
            source, operation, context.resolvedEngine(),
            maximize = source.embeddedObjectiveSense == ObjectiveSense.MAXIMIZE,
            cancellation = stop,
            boundCancellation = context.routingCancellation(),
            linearToleranceEnvelope = context.options.sourceOptions.linearToleranceEnvelope,
        )
        SourceSetup.prepare(request, onLpStats = { lpStats = it })
    }
    val elapsed = start.elapsedNow().inWholeMilliseconds
    context.logRoute(invocation.route, elapsed)
    return Solvable(
        finite = null,
        render = { error("linear source publication requires its checked original coordinates") },
        objectiveValue = null,
        rendering = SourceRendering.LinearSource(invocation, render),
        routingLpStats = lpStats,
        routingElapsedMs = admissionElapsedMs + elapsed,
        sourceInvocation = invocation,
    )
}

internal fun preparedSourceSolvable(
    invocation: PreparedSourceInvocation,
    render: (Sample) -> String,
    renderOpen: (OpenTheoryAssignment) -> String,
    routingLpStats: LpStats = LpStats(),
    routingElapsedMs: Long = 0,
): Solvable {
    if (SourceSetup.executionKind(invocation) != SourceExecutionKind.FINITE) {
        return Solvable(
            finite = null,
            render = { error("source arithmetic retains its exact coordinate renderer") },
            objectiveValue = null,
            rendering = SourceRendering.ExactSource(invocation, renderOpen),
            routingLpStats = routingLpStats,
            routingElapsedMs = routingElapsedMs,
            sourceInvocation = invocation,
        )
    }
    val objective = invocation.sourceObjective
    val realObjective = objective?.takeIf { it.realCoefficients.any { coefficient -> coefficient != 0.0 } }
    return Solvable(
        finite = invocation.finiteShape(),
        render = render,
        objectiveValue = objective?.takeIf { realObjective == null }
            ?.let { linear -> { sample -> linear.evaluateLong(sample) } },
        continuousObjectiveValue = realObjective?.let { linear ->
            { sample -> linear.evaluateExact(sample).toDouble() }
        },
        routingLpStats = routingLpStats,
        routingElapsedMs = routingElapsedMs,
    )
}

internal fun mipFunctionSolvable(
    source: MipFunctionSource,
    context: RunContext,
    elapsedMs: Long,
): Solvable {
    val problem = source.problem
    val integers = problem.intVarNames
    val reals = problem.realVarNames
    val render: (OpenTheoryAssignment) -> String = { point ->
        buildString {
            append("v")
            for (name in source.columnNames) {
                val integer = integers[name]
                val value = if (integer != null) point.intValue(integer) else point.realValue(reals.getValue(name))
                append(" $name=$value")
            }
        }
    }
    return attachedSourceSolvable(
        SourceAttachment(problem, context.config.problemSettings()),
        context,
        render,
        elapsedMs,
    )
}
