package com.eignex.klause.cli.driver

import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteSolveShape
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.PreparedSourceInvocation
import com.eignex.klause.solver.pipeline.maximizeSourceObjective
import com.eignex.klause.stats.LpStats
import com.eignex.util.numbers.BigFraction

// A parsed instance lowered to what the solve driver needs, independent of the mode.
internal class Solvable(
    private val finite: FiniteSolveShape?,
    val render: (Sample) -> String,
    // Sign-corrected, in source-model units.
    val objectiveValue: ((Sample) -> Long)?,
    val continuousObjectiveValue: ((Sample) -> Double)? = null,
    val rendering: SourceRendering = SourceRendering.FiniteCp,
    val routingLpStats: LpStats = LpStats(),
    val routingElapsedMs: Long = 0L,
    val sourceInvocation: PreparedSourceInvocation?,
    val exactObjectiveValue: ((Sample) -> BigFraction)? = null,
) {
    val optimize: Boolean get() = sourceInvocation?.operation == ExecutionOperation.OPTIMIZE
    val maximize: Boolean get() = sourceInvocation?.maximizeSourceObjective == true
    val finiteProblem: Problem get() = requireNotNull(finite) { "open model was not materialized" }.problem
}

internal sealed interface SourceRendering {
    data class LinearSource(
        val invocation: PreparedSourceInvocation,
        val render: (com.eignex.klause.solver.validation.LinearSourceWitness) -> String,
    ) : SourceRendering

    data class ExactSource(val invocation: PreparedSourceInvocation, val render: (OpenTheoryAssignment) -> String) :
        SourceRendering

    data object FiniteCp : SourceRendering
}
