package com.eignex.klause.localsearch

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.count.CountingRunner
import com.eignex.klause.count.SamplingConfig
import com.eignex.klause.engine.ResumableSearch
import com.eignex.klause.engine.ResumableSolve
import com.eignex.klause.engine.SearchStream
import com.eignex.klause.engine.StatelessSession
import com.eignex.klause.result.MinimizeResult
import com.eignex.klause.result.SampleResult
import com.eignex.klause.result.SolveResult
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

    @InternalKlauseApi
    val warmState: WarmState get() = warm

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

    @InternalKlauseApi
    override fun solveScoped(params: LocalSearchParams): SolveResult = solver.solve(params, warm)

    @InternalKlauseApi
    override val counting: CountingRunner get() = solver.counting

    @InternalKlauseApi
    override fun resumableSolveScoped(params: LocalSearchParams): ResumableSolve =
        solver.resumableSolve(params, warm)

    @InternalKlauseApi
    override fun resumableScoped(objective: Objective, params: LocalSearchParams): ResumableSearch =
        solver.resumable(objective, params, warm)

    @InternalKlauseApi
    override fun samplesScoped(params: LocalSearchParams): Sequence<Sample> =
        solver.samples(params, warm)

    @InternalKlauseApi
    override fun enumerateScoped(params: LocalSearchParams): Sequence<Sample> =
        solver.samples(params, warm)

    @InternalKlauseApi
    override fun minimizeScoped(objective: Objective, params: LocalSearchParams): MinimizeResult =
        solver.improvements(objective, params, warm).last()

    @InternalKlauseApi
    override fun improvementsScoped(
        objective: Objective,
        params: LocalSearchParams,
    ): Sequence<MinimizeResult> =
        solver.improvements(objective, params, warm)

    @InternalKlauseApi
    override fun openSamplesScoped(params: LocalSearchParams): SearchStream<Sample> =
        solver.openSamples(params, warm)

    @InternalKlauseApi
    override fun openQualitySamplesScoped(
        config: SamplingConfig,
        params: LocalSearchParams,
    ): SearchStream<Sample> =
        solver.openSamples(config, params, warm)

    @InternalKlauseApi
    override fun openEnumerateScoped(params: LocalSearchParams): SearchStream<Sample> =
        solver.openSamples(params, warm)

    @InternalKlauseApi
    override fun openImprovementsScoped(
        objective: Objective,
        params: LocalSearchParams,
    ): SearchStream<MinimizeResult> =
        solver.openImprovements(objective, params, warm)
}
