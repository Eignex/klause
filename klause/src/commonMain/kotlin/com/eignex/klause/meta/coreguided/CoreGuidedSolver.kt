package com.eignex.klause.meta.coreguided

import com.eignex.klause.backtrack.BacktrackParams
import com.eignex.klause.backtrack.BacktrackRelaxationProvider
import com.eignex.klause.backtrack.BacktrackSolver
import com.eignex.klause.backtrack.BacktrackTuning
import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.scopedApproximateCount
import com.eignex.klause.count.scopedCount
import com.eignex.klause.count.scopedExactCount
import com.eignex.klause.engine.ResumableOptimizer
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.Session
import com.eignex.klause.engine.Solver
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.propagation.PropagationProblem
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.TerminationReason
import com.eignex.klause.result.withSourceSemantics
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solver.objective.LinearObjective
import com.eignex.klause.solver.objective.Objective

internal class CoreGuidedSolver(
    override val problem: BakedProblem,
    private val relaxation: BacktrackRelaxationProvider? = null,
    private val maximumWork: Long? = null,
    private val maximumMillis: Long? = null,
    private val coreRefinement: CoreRefinementMode = CoreRefinementMode.AUTO,
    private val continueProductive: Boolean = false,
    private val nativeWatchProjection: PropagationProblem? = null,
    private val backtrackTuning: BacktrackTuning = BacktrackTuning.DEFAULT,
) :
    Solver<BacktrackParams> by BacktrackSolver(problem, tuning = backtrackTuning, relaxation = relaxation),
    ResumableOptimizer<BacktrackParams> {
    override fun session(): Session<BacktrackParams> = object : StatelessSession<BacktrackParams>(this) {
        override fun approximateCountScoped(assumptions: Assumptions, config: ApproxCountConfig): Count =
            solver.problem.scopedApproximateCount(assumptions, config, relaxation)

        override fun exactCountScoped(assumptions: Assumptions, config: ExactCountConfig): Sequence<Count> =
            solver.problem.scopedExactCount(assumptions, config, relaxation)

        override fun countScoped(assumptions: Assumptions, config: CountConfig): Count =
            solver.problem.scopedCount(assumptions, config, relaxation)
    }

    override fun resumable(objective: Objective, params: BacktrackParams): ResumableSearch {
        // Cores relax the terms of a linear objective; a score has none.
        require(objective is LinearObjective) {
            "core-guided search minimizes only a LinearObjective; another Objective needs a search by its score, " +
                "such as BacktrackSolver"
        }
        return CoreGuidedSearch(problem, objective, params, relaxation = relaxation, maximumWork = maximumWork,
            maximumMillis = maximumMillis, coreRefinement = coreRefinement, continueProductive = continueProductive,
            nativeWatchProjection = nativeWatchProjection, backtrackTuning = backtrackTuning)
    }

    override fun minimize(objective: Objective, params: BacktrackParams): MinimizeResult =
        resumable(objective, params).use { handle ->
            var result: MinimizeResult? = null
            var incumbent: MinimizeResult.WithSample? = null
            while (result == null && !params.cancellation()) {
                result = handle.runSlice(params.cancellation, Long.MAX_VALUE, -1L) { incumbent = it }
            }
            result ?: incumbent?.let {
                MinimizeResult.BestFound(it.sample, it.objective, TerminationReason.Cancelled, handle.stats)
            } ?: MinimizeResult.Unknown(TerminationReason.Cancelled, handle.stats)
        }.withSourceSemantics(problem.semantics)
}
