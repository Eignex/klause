package com.eignex.klause.cli.driver

import com.eignex.klause.ir.Problem
import com.eignex.klause.ir.SearchHints
import com.eignex.klause.localsearch.DefinitionalSweep
import com.eignex.klause.solver.Sample
import com.eignex.klause.solver.objective.IncrementalObjective
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.pipeline.ExecutionOperation
import com.eignex.klause.solver.pipeline.FiniteSolveShape
import com.eignex.klause.solver.pipeline.OpenTheoryAssignment
import com.eignex.klause.solver.pipeline.PreparedSourceInvocation
import com.eignex.klause.solver.pipeline.maximizeSourceObjective
import com.eignex.klause.solver.result.LpStats
import com.eignex.klause.solver.result.TerminationReason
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
    // Checks a source-space sample under tolerance semantics; null keeps exact semantics.
    val toleranceCheck: ((Sample) -> Boolean)? = null,
    val numericalCompletion: Boolean = false,
    val sourceInvocation: PreparedSourceInvocation? = finite?.sourceInvocation,
    val exactObjectiveValue: ((Sample) -> BigFraction)? = null,
) {
    fun withToleranceCheck(check: (Sample) -> Boolean): Solvable = Solvable(
        finite,
        render,
        objectiveValue,
        continuousObjectiveValue,
        rendering,
        routingLpStats,
        routingElapsedMs,
        check,
        numericalCompletion,
        sourceInvocation,
        exactObjectiveValue,
    )

    fun withNumericalCompletion(): Solvable = Solvable(
        finite, render, objectiveValue,
        continuousObjectiveValue, rendering, routingLpStats, routingElapsedMs, toleranceCheck, true, sourceInvocation,
        exactObjectiveValue,
    )

    val problem: Problem? get() = finite?.problem
    val optimize: Boolean get() = finite?.optimize
        ?: (sourceInvocation?.operation == ExecutionOperation.OPTIMIZE)
    val maximize: Boolean get() = finite?.maximize ?: sourceInvocation?.maximizeSourceObjective ?: false
    val lsObjective: IncrementalObjective? get() = finite?.localSearchObjective
    val linearObjective: LinearObjective? get() = finite?.linearObjective
    val objVarId: Int? get() = finite?.objectiveIntVar
    val definitionalSweep: DefinitionalSweep? get() = finite?.definitionalSweep
    val searchHints: SearchHints? get() = finite?.searchHints
    val finiteShape: FiniteSolveShape get() = requireNotNull(finite) { "open model was not materialized" }
    val finiteProblem: Problem get() = requireNotNull(problem) { "open model was not materialized" }
}

internal sealed interface SourceRendering {
    data class LinearSource(
        val invocation: PreparedSourceInvocation,
        val render: (com.eignex.klause.solver.validation.LinearSourceWitness) -> String,
    ) : SourceRendering

    data class ExactSource(val invocation: PreparedSourceInvocation, val render: (OpenTheoryAssignment) -> String) :
        SourceRendering

    data object FiniteCp : SourceRendering

    data class Interrupted(val reason: TerminationReason) : SourceRendering
}
