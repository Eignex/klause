package com.eignex.klause.cli.driver

import com.eignex.klause.cli.cliLogger
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.fileName
import com.eignex.klause.ir.BoolFoldDefinition
import com.eignex.klause.ir.DefinitionHint
import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.DeferredSource
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.PreparedSourceInvocation
import com.eignex.klause.solver.pipeline.SourceAttachment
import com.eignex.klause.solver.pipeline.SourceExecutionKind
import com.eignex.klause.solver.pipeline.SourceSetup
import com.eignex.klause.solver.pipeline.executionKind
import com.eignex.klause.solver.pipeline.sourceObjective
import com.eignex.klause.stats.LpStats
import com.eignex.klause.util.ExecutionControl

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
    renderFinite: (Sample) -> String = { error("source requires its exact coordinate renderer") },
    preparationStop: ExecutionControl? = null,
    onPrepared: (PreparedSourceInvocation) -> Unit = {},
): Solvable {
    val (invocation, lpStats, elapsed) = context.routeSource(onPrepared = onPrepared) { control ->
        val stop = preparationStop?.let { control or it } ?: control
        context.sourceRequest(source, stop)
    }
    return preparedSourceSolvable(
        invocation,
        renderFinite,
        render,
        routingLpStats = lpStats,
        routingElapsedMs = admissionElapsedMs + elapsed,
        realObjectiveValue = LinearObjective::evaluate,
    )
}

internal fun booleanSourceSolvable(
    path: String,
    document: DeferredSource,
    size: String,
    context: RunContext,
    render: ((Int) -> Boolean) -> String,
): Solvable {
    cliLogger(context.options.verbose, context.diagnostic, context.commentPrefix).v {
        "parsed ${fileName(path)}: $size"
    }
    return attachedSourceSolvable(
        SourceAttachment(document, context.config.problemSettings()),
        context,
        { assignment -> render(assignment::boolValue) },
        admissionElapsedMs = 0L,
        renderFinite = { sample -> render(sample::boolValue) },
    )
}

internal fun preparedSourceSolvable(
    invocation: PreparedSourceInvocation,
    render: (Sample) -> String,
    renderOpen: (OpenTheoryAssignment) -> String,
    routingLpStats: LpStats = LpStats(),
    routingElapsedMs: Long = 0,
    realObjectiveValue: (LinearObjective, Sample) -> Double = { linear, sample ->
        linear.evaluateExact(sample).toDouble()
    },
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
        continuousObjectiveValue = realObjective?.let { linear -> { sample -> realObjectiveValue(linear, sample) } },
        routingLpStats = routingLpStats,
        routingElapsedMs = routingElapsedMs,
        sourceInvocation = invocation,
        exactObjectiveValue = exactObjective,
    )
}
