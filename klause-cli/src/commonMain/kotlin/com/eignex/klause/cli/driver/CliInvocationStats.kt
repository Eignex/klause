package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.solver.plan.ExecutionOperation
import com.eignex.klause.solver.plan.PreparedPlanDecline
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
import com.eignex.klause.solver.source.SourceProblemRoute
import com.eignex.klause.solver.source.executionKind
import com.eignex.klause.stats.SearchStats
import com.eignex.klause.stats.SolveStats

internal data class CliInvocationStats(
    val frontendLoadMs: Long?,
    val frontendRouting: CliRoutingStats?,
    val solvePipeline: String,
    val declaredTheoryRoute: String?,
) {
    fun pairs(stats: SolveStats): List<Pair<String, String>> = buildList {
        frontendLoadMs?.let { add("frontendLoadMs" to it.toString()) }
        frontendRouting?.let {
            add("frontendRoutingMs" to it.elapsedMs.toString())
            add("frontendRoutingOutcome" to it.outcome)
        }
        add("solvePipeline" to solvePipeline)
        declaredTheoryRoute?.let { add("declaredTheoryRoute" to it) }
        stats.run.backend.takeIf { it.isNotEmpty() }?.let { add("reportedBackend" to it) }
        addAll(nativeCpStatPairs(stats.search))
    }
}

internal fun cliInvocationStats(context: RunContext, rendering: SourceRendering): CliInvocationStats {
    val invocation = (rendering as? SourceRendering.ExactSource)?.invocation
    val route = invocation?.route
    val preparationDeclined = route is SourceProblemRoute.Declined ||
        (route is SourceProblemRoute.UnsupportedOpen && route.preparedPlan.decline == PreparedPlanDecline.RESOURCE)
    val kind = invocation?.executionKind
    val numericalPolynomial = invocation != null && route is SourceProblemRoute.Polynomial &&
        invocation.arithmetic == SourceArithmetic.NUMERICAL
    return CliInvocationStats(
        context.loadElapsedMs,
        context.frontendRouting,
        when (rendering) {
            is SourceRendering.LinearSource -> "linear-source"

            is SourceRendering.ExactSource -> when {
                preparationDeclined -> "declined"
                numericalPolynomial -> "numerical-polynomial"
                else -> rendering.nativePipelineName(requireNotNull(kind))
            }

            SourceRendering.FiniteCp -> "finite-cp"
        },
        when (rendering) {
            is SourceRendering.ExactSource -> when {
                preparationDeclined -> null

                kind == SourceExecutionKind.LINEAR ->
                    (rendering.invocation.route as SourceProblemRoute.OpenTheory)
                        .request.route.name.lowercase()

                kind in setOf(SourceExecutionKind.HEURISTIC, SourceExecutionKind.REFUTED) -> null

                kind == SourceExecutionKind.FUNCTIONS -> "transcendental"

                numericalPolynomial -> "numerical_nra"

                rendering.inexactInteger(kind) -> "incomplete_nia"

                rendering.invocation.operation == ExecutionOperation.OPTIMIZE -> "quadratic_optimization"

                kind == SourceExecutionKind.NONLINEAR_INTEGER -> "incomplete_nia"

                else -> "exact_nra"
            }

            else -> null
        },
    )
}

private fun nativeCpStatPairs(search: SearchStats): List<Pair<String, String>> {
    // Default search snapshots contain zeros without any native fixpoint measurement.
    val active = search.propagationWork.sum > 0 || search.rootPropagationWork.sum > 0 ||
        search.propagationNanos.sum > 0 || search.rootPropagationNanos.sum > 0
    if (!active) return emptyList()
    return listOf(
        "nativeCpPropagationWork" to search.propagationWork.sum.toLong().toString(),
        "nativeCpRootPropagationWork" to search.rootPropagationWork.sum.toLong().toString(),
        "nativeCpPropagationMs" to (search.propagationNanos.sum.toLong() / NANOS_PER_MS).toString(),
        "nativeCpRootPropagationMs" to (search.rootPropagationNanos.sum.toLong() / NANOS_PER_MS).toString(),
    )
}

private const val NANOS_PER_MS = 1_000_000L

private fun SourceRendering.ExactSource.inexactInteger(kind: SourceExecutionKind?): Boolean =
    kind == SourceExecutionKind.NONLINEAR_INTEGER && invocation.arithmetic != SourceArithmetic.EXACT

private fun SourceRendering.ExactSource.nativePipelineName(kind: SourceExecutionKind): String {
    if (kind == SourceExecutionKind.LINEAR) return "open-theory"
    if (kind == SourceExecutionKind.HEURISTIC) return "open-local-search"
    if (kind == SourceExecutionKind.REFUTED) return "refuted"
    if (invocation.operation == ExecutionOperation.OPTIMIZE && kind != SourceExecutionKind.FUNCTIONS &&
        !inexactInteger(kind)
    ) {
        return if (kind == SourceExecutionKind.NONLINEAR_INTEGER) "quadratic-integer" else "quadratic-polynomial"
    }
    return when (kind) {
        SourceExecutionKind.NONLINEAR_INTEGER -> "nonlinear-integer-theory"
        SourceExecutionKind.FUNCTIONS -> "transcendental-theory"
        else -> "polynomial-theory"
    }
}
