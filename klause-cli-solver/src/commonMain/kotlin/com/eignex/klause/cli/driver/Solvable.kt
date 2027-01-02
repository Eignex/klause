package com.eignex.klause.cli.driver

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.cli.config.RunContext
import com.eignex.klause.cli.mode.ModeSession
import com.eignex.klause.cli.nowMillis
import com.eignex.klause.cli.output.OutputProtocol
import com.eignex.klause.ir.Problem
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.open.OpenTheoryAssignment
import com.eignex.klause.solver.source.PreparedSourceInvocation
import com.eignex.klause.solver.source.maximizeSourceObjective
import com.eignex.klause.solver.validation.LinearSourceWitness
import com.eignex.klause.source.ExecutionOperation
import com.eignex.klause.stats.LpStats
import com.eignex.util.numbers.BigFraction

@InternalKlauseApi
interface SolverModeSession : ModeSession {
    fun load(path: String, context: RunContext): Solvable

    override fun solve(path: String, context: RunContext, makeOutput: () -> OutputProtocol) {
        val loadStart = nowMillis()
        val solvable = load(path, context)
        context.loadElapsedMs = nowMillis() - loadStart
        SolveCore.solve(solvable, context, makeOutput())
    }
}

// Each prepared source carries only the renderer for its route.
@InternalKlauseApi
sealed class Solvable(val invocation: PreparedSourceInvocation, val routingLpStats: LpStats) {
    val optimize: Boolean get() = invocation.operation == ExecutionOperation.OPTIMIZE
    val maximize: Boolean get() = invocation.maximizeSourceObjective
    val finiteProblem: Problem get() = invocation.finiteProblem

    @InternalKlauseApi
    class LinearSource(
        invocation: PreparedSourceInvocation,
        stats: LpStats,
        val render: (LinearSourceWitness) -> String,
    ) : Solvable(invocation, stats)

    @InternalKlauseApi
    class ExactSource(
        invocation: PreparedSourceInvocation,
        stats: LpStats,
        val render: (OpenTheoryAssignment) -> String,
    ) : Solvable(invocation, stats)

    @InternalKlauseApi
    class Finite(
        invocation: PreparedSourceInvocation,
        stats: LpStats,
        val render: (Sample) -> String,
        // Sign-corrected, in source-model units.
        val exactObjectiveValue: ((Sample) -> BigFraction)?,
        val continuousObjectiveValue: ((Sample) -> Double)?,
    ) : Solvable(invocation, stats)
}
