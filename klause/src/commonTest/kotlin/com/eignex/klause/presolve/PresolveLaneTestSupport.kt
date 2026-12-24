package com.eignex.klause.presolve

import com.eignex.klause.ir.Problem
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.bake
import com.eignex.klause.stats.PresolveLane
import com.eignex.klause.util.ExecutionControl

// Presolves [problem] in the source lane, with this budget recording the passes and stopping them once it is spent.
internal fun PresolveBudget.presolveSource(
    problem: Problem,
    passes: String,
    context: PresolveContext = PresolveContext.EMPTY,
): SourcePresolved = Presolver.runSource(
    problem, PresolveConfig.parse(passes), context.copy(presolveBudget = this), orSpent(ExecutionControl.Never),
)

// The finite counterpart of [presolveSource].
internal fun PresolveBudget.presolveFinite(
    problem: BakedProblem,
    passes: String,
    context: PresolveContext = PresolveContext.EMPTY,
): Presolved = Presolver.run(
    problem, PresolveConfig.parse(passes), context.copy(presolveBudget = this), orSpent(ExecutionControl.Never),
)

// The model [lane] leaves behind. The finite lane bakes [problem] first unless it is baked already.
internal fun PresolveBudget.presolveIn(
    lane: PresolveLane,
    problem: Problem,
    passes: String,
    context: PresolveContext = PresolveContext.EMPTY,
): Problem = when (lane) {
    PresolveLane.SOURCE -> presolveSource(problem, passes, context).problem
    PresolveLane.FINITE -> presolveFinite(problem as? BakedProblem ?: problem.bake(), passes, context).problem
}
