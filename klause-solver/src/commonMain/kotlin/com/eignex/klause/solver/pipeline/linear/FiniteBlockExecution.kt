package com.eignex.klause.solver.pipeline.linear

import com.eignex.klause.arithmetic.transcendental.TranscendentalArithmetic
import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.lp.bounding.withLp
import com.eignex.klause.lp.engine.LpSolveContext
import com.eignex.klause.lp.relaxation.forProblem
import com.eignex.klause.presolve.PresolveClauseEliminator
import com.eignex.klause.projection.PreparedFactorProjections
import com.eignex.klause.propagation.bake
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.solver.execution.openResult
import com.eignex.klause.solver.open.OpenTheoryExecution
import com.eignex.klause.solver.open.OpenTheoryResult
import com.eignex.klause.solver.open.TheoryParams
import com.eignex.klause.solver.open.preparationStopReason
import com.eignex.klause.solver.source.EngineTuning
import com.eignex.klause.stats.SolveStats
import kotlin.coroutines.cancellation.CancellationException

internal fun solveIndependentFinite(
    projections: PreparedFactorProjections,
    params: TheoryParams,
    tuning: EngineTuning = EngineTuning.DEFAULT,
): OpenTheoryExecution {
    val stop = params.cancellation.includingStop(params.timeout)
    return OpenTheoryExecution.Satisfy(solveFiniteBlock(projections, BacktrackParams(
        maxDecisions = params.maxDecisions,
        maxInstructions = params.maxInstructions,
        nodeBudget = params.nodeBudget,
        randomSeed = params.randomSeed,
        cancellation = stop,
    ), tuning) { params.preparationStopReason(stop) })
}

internal fun solveFiniteBlock(
    projections: PreparedFactorProjections,
    params: BacktrackParams,
    tuning: EngineTuning,
    stopReason: () -> TerminationReason,
): OpenTheoryResult {
    val stop = params.cancellation
    try {
        if (!stop()) {
            val solveContext = LpSolveContext.forProblem(
                projections.problem,
                projections.problem.semantics.relaxesFeasibility,
                tuning = tuning.lp.engine,
            )
            return BacktrackSolver.withLp(
                projections.problem.bake(projections, stop), solveContext, tuning = tuning.backtrack,
                lpTuning = tuning.lp, clauseEliminator = PresolveClauseEliminator,
                realArithmetic = ::TranscendentalArithmetic,
            ).solve(params).openResult()
        }
    } catch (_: CancellationException) {
        // Reported below as a stop before a verdict.
    }
    return OpenTheoryResult.Unknown(stopReason(), SolveStats.EMPTY)
}
