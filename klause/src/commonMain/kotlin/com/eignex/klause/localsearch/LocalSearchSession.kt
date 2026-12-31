package com.eignex.klause.localsearch

import com.eignex.klause.count.ApproxCountConfig
import com.eignex.klause.count.Count
import com.eignex.klause.count.CountConfig
import com.eignex.klause.count.ExactCountConfig
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.count.scopedApproximateCountWithCompleter
import com.eignex.klause.count.scopedCountWithCompleter
import com.eignex.klause.count.scopedExactCountWithCompleter
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
import com.eignex.klause.solution.Assumptions
import com.eignex.klause.solution.Sample
import com.eignex.klause.solver.objective.Objective

/**
 * A scoped local-search session retaining learned factor weights across fresh searches.
 * Weights sync into each search at initialization and out at every published sample or incumbent,
 * and at search completion. Closing an early stream preserves its latest published warm state.
 *
 * Single-threaded: an active stream or resumable handle excludes scope changes, [reset] and other
 * searches. Local-search strategy and restart policy also require exclusive use across sessions
 * sharing the same solver. Fresh calls retain weights; resumable slices additionally retain the
 * assignment, RNG and restart progress.
 */
class LocalSearchSession(override val solver: LocalSearchSolver) : StatelessSession<LocalSearchParams>(solver) {
    private val warm = WarmState()

    /** Discard learned state; requires an open, idle session. */
    fun reset() {
        ensureAvailable()
        warm.reset()
    }

    /** Release the active search and discard learned weights; idempotent. */
    override fun close() {
        try {
            super.close()
        } finally {
            warm.reset()
        }
    }

    internal val warmState: WarmState get() = warm

    override fun solve(params: LocalSearchParams): SolveResult = super.solve(params)
    override fun sample(params: LocalSearchParams): SampleResult = super.sample(params)
    override fun samples(params: LocalSearchParams): Sequence<Sample> = super.samples(params)
    override fun samples(config: SamplingConfig, params: LocalSearchParams): Sequence<Sample> =
        super.samples(config, params)
    override fun enumerate(params: LocalSearchParams): Sequence<Sample> = super.enumerate(params)
    override fun minimize(objective: Objective, params: LocalSearchParams): MinimizeResult =
        super.minimize(objective, params)
    override fun improvements(objective: Objective, params: LocalSearchParams): Sequence<MinimizeResult> =
        super.improvements(objective, params)

    override fun resumableSolve(params: LocalSearchParams): ResumableSolve = checkNotNull(super.resumableSolve(params))

    override fun resumable(objective: Objective, params: LocalSearchParams): ResumableSearch =
        checkNotNull(super.resumable(objective, params))

    internal override fun solveScoped(params: LocalSearchParams): SolveResult = solver.solve(params, warm)
    internal override fun approximateCountScoped(assumptions: Assumptions, config: ApproxCountConfig): Count =
        solver.problem.scopedApproximateCountWithCompleter(assumptions, config, solver.countingCompleter)
    internal override fun exactCountScoped(assumptions: Assumptions, config: ExactCountConfig): Sequence<Count> =
        solver.problem.scopedExactCountWithCompleter(assumptions, config, solver.countingCompleter)
    internal override fun countScoped(assumptions: Assumptions, config: CountConfig): Count =
        solver.problem.scopedCountWithCompleter(assumptions, config, solver.countingCompleter)
    internal override fun resumableSolveScoped(params: LocalSearchParams): ResumableSolve =
        solver.resumableSolve(params, warm)
    internal override fun resumableScoped(objective: Objective, params: LocalSearchParams): ResumableSearch =
        solver.resumable(objective, params, warm)
    internal override fun samplesScoped(params: LocalSearchParams): Sequence<Sample> =
        solver.samples(params, warm)
    internal override fun enumerateScoped(params: LocalSearchParams): Sequence<Sample> =
        solver.samples(params, warm)
    internal override fun minimizeScoped(objective: Objective, params: LocalSearchParams): MinimizeResult =
        solver.improvements(objective, params, warm).last()
    internal override fun improvementsScoped(
        objective: Objective,
        params: LocalSearchParams,
    ): Sequence<MinimizeResult> =
        solver.improvements(objective, params, warm)
    internal override fun openSamplesScoped(params: LocalSearchParams): SearchStream<Sample> =
        solver.openSamples(params, warm)
    internal override fun openQualitySamplesScoped(
        config: SamplingConfig,
        params: LocalSearchParams,
    ): SearchStream<Sample> =
        solver.openSamples(config, params, warm)
    internal override fun openEnumerateScoped(params: LocalSearchParams): SearchStream<Sample> =
        solver.openSamples(params, warm)
    internal override fun openImprovementsScoped(
        objective: Objective,
        params: LocalSearchParams,
    ): SearchStream<MinimizeResult> =
        solver.openImprovements(objective, params, warm)
}
