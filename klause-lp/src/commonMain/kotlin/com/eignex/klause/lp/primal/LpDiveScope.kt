package com.eignex.klause.lp.primal

import com.eignex.klause.lp.engine.Basis
import com.eignex.klause.lp.engine.FloatLpResult
import com.eignex.klause.lp.engine.LpBoundAssertion
import com.eignex.klause.lp.engine.LpBoundBatchResult
import com.eignex.klause.lp.engine.LpFloatAllowance
import com.eignex.klause.lp.engine.LpFloatTermination
import com.eignex.klause.lp.engine.LpScopedRow
import com.eignex.klause.lp.engine.LpScopedSolver
import com.eignex.klause.lp.engine.adaptedTo
import com.eignex.klause.util.ExecutionControl

// The restricted LP a primal heuristic tightens inside a scope its owner pushed on `solver`. Each step starts from the
// live factors while they survive and from `parentBasis` otherwise. The owner restores `solver` when the search ends.
internal class LpDiveScope(val solver: LpScopedSolver, val parentBasis: Basis?, var liveFactors: Boolean) {
    var appendedRow = false

    // `workLimit` is read once the bounds hold: 0 leaves the solve uncapped, null abandons the step. `settle` charges
    // the solve and answers whether its factors can start the next one.
    @Suppress("LongParameterList")
    inline fun solve(
        iterationLimit: Int,
        stop: ExecutionControl,
        assertions: () -> List<LpBoundAssertion>,
        workLimit: () -> Long?,
        settle: () -> Boolean,
        optimum: (FloatLpResult?) -> FloatLpResult?,
    ): LpDiveStep {
        if (stop() || iterationLimit <= 0) return LpDiveStep.Stopped
        val bounds = assertions()
        if (bounds.isNotEmpty()) {
            when (solver.assertBounds(bounds, stop)) {
                is LpBoundBatchResult.Declined -> return LpDiveStep.Stopped
                is LpBoundBatchResult.Conflict -> return LpDiveStep.Infeasible
                is LpBoundBatchResult.Applied -> if (solver.state.conflict != null) return LpDiveStep.Infeasible
            }
        }
        val work = workLimit() ?: return LpDiveStep.Stopped
        val warm = if (liveFactors) null else parentBasis?.adaptedTo(solver.state.model)
        liveFactors = false
        val attempt = solver.solveRefinementFloat(warm, stop, LpFloatAllowance(work, iterationLimit))
        liveFactors = settle()
        return when (solver.lastFloatTermination) {
            LpFloatTermination.OPTIMAL_CANDIDATE ->
                optimum(attempt?.second)?.let(LpDiveStep::Optimal) ?: LpDiveStep.Stopped
            LpFloatTermination.INFEASIBLE_CANDIDATE -> LpDiveStep.Infeasible
            else -> LpDiveStep.Stopped
        }
    }

    inline fun append(iterationLimit: Int, stop: ExecutionControl, rows: () -> List<LpScopedRow>): Boolean {
        if (stop() || iterationLimit <= 0) return false
        if (!solver.append(emptyList(), rows(), scoped = true, token = stop)) return false
        appendedRow = true
        liveFactors = false
        return true
    }
}
