package com.eignex.klause.cli.driver

import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.stats.CliRoutingStats
import com.eignex.klause.solver.source.SourceArithmetic
import com.eignex.klause.solver.source.SourceExecutionKind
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

internal fun cliInvocationStats(context: RunContext, solvable: Solvable): CliInvocationStats {
    val (pipeline, theory) = when (solvable) {
        is Solvable.LinearSource -> "linear-source" to null
        is Solvable.Finite -> "finite-cp" to null
        is Solvable.ExactSource -> solvable.pipelineNames()
    }
    return CliInvocationStats(context.loadElapsedMs, context.frontendRouting, pipeline, theory)
}

private fun Solvable.ExactSource.pipelineNames(): Pair<String, String?> {
    if (invocation.declineReason != null) return "declined" to null
    val kind = invocation.executionKind
    return when {
        kind == SourceExecutionKind.LINEAR ->
            "open-theory" to requireNotNull(invocation.theoryPipeline).name.lowercase()
        kind == SourceExecutionKind.HEURISTIC -> "open-local-search" to null
        kind == SourceExecutionKind.REFUTED -> "refuted" to null
        kind == SourceExecutionKind.FUNCTIONS -> "transcendental-theory" to "transcendental"
        kind == SourceExecutionKind.POLYNOMIAL && invocation.arithmetic == SourceArithmetic.NUMERICAL ->
            "numerical-polynomial" to "numerical_nra"
        kind == SourceExecutionKind.NONLINEAR_INTEGER ->
            if (optimize && invocation.arithmetic == SourceArithmetic.EXACT)
                "quadratic-integer" to "quadratic_optimization"
            else "nonlinear-integer-theory" to "incomplete_nia"
        kind == SourceExecutionKind.SESSION -> (if (optimize) "quadratic-polynomial" else "smt-incremental") to null
        optimize -> "quadratic-polynomial" to "quadratic_optimization"
        else -> "polynomial-theory" to "exact_nra"
    }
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
