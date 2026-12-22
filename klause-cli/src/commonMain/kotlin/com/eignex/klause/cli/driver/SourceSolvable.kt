package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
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
import com.eignex.klause.util.ExecutionControl
import com.eignex.util.numbers.BigFraction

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
    val (invocation, lpStats, elapsed) = context.routeSource { stop ->
        val source = if (definedVars.isEmpty() && boolFolds.isEmpty()) {
            SourceAttachment(problem, definitionHints, searchHints)
        } else {
            SourceAttachment(problem, definedVars, boolFolds, definitionHints, searchHints)
        }
        val objective = if (maximize) minimizedObjective?.negated() else minimizedObjective
        context.sourceRequest(source, stop, objective, maximize)
    }
    return preparedSourceSolvable(invocation, render, renderOpen, lpStats, elapsed)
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
    preparationStop: ExecutionControl? = null,
    onPrepared: (PreparedSourceInvocation) -> Unit = {},
): Solvable {
    val (invocation, lpStats, elapsed) = context.routeSource(onPrepared = onPrepared) { control ->
        val stop = preparationStop?.let { control or it } ?: control
        if (quadraticObjective != null) {
            SourceSetupRequest(
                source, context.resolvedEngine(), quadraticObjective, sense,
                cancellation = stop,
                boundCancellation = context.routingCancellation(),
            )
        } else {
            context.sourceRequest(source, stop, objective, maximize = sense == ObjectiveSense.MAXIMIZE)
        }
    }
    if (invocation.route is SourceProblemRoute.Finite) {
        val resolvedObjective = objective ?: invocation.sourceObjective
        val realObjective = resolvedObjective?.takeIf { linear ->
            linear.realCoefficients.any { it != 0.0 }
        }
        val exactObjective = exactObjectiveValue ?: invocation.exactObjectiveValue
            ?: resolvedObjective?.takeIf { realObjective == null }?.let { linear -> linear::evaluateExact }
        return Solvable(
            finite = invocation.finiteShape(),
            render = renderFinite,
            objectiveValue = resolvedObjective?.takeIf { realObjective == null }
                ?.let { linear -> { sample -> linear.evaluateLong(sample) } },
            continuousObjectiveValue = realObjective?.let { linear -> { sample -> linear.evaluate(sample) } },
            routingLpStats = lpStats,
            routingElapsedMs = admissionElapsedMs + elapsed,
            exactObjectiveValue = exactObjective,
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
    val (invocation, lpStats, elapsed) = context.routeLinearSource(source)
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
    val exactObjective = invocation.exactObjectiveValue
        ?: objective?.takeIf { realObjective == null }?.let { linear -> linear::evaluateExact }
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
        exactObjectiveValue = exactObjective,
    )
}
