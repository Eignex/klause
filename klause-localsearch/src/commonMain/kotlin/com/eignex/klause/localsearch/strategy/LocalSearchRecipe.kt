package com.eignex.klause.localsearch.strategy

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.propagation.BakedProblem
import com.eignex.klause.solver.search.CandidateCompletion
import com.eignex.klause.solver.search.ContinuousLocalSupport

/**
 * A named local-search recipe: a [SourceDrivenStrategy], whose schedule carries the restart cadence, plus the
 * solver-level knobs the strategy does not own.
 */
class LocalSearchRecipe(
    /** External name (CLI, telemetry). */
    val label: String,
    /** Drives the feasibility phase, and the optimize phase when [optimizeStrategy] is null. */
    val strategy: SourceDrivenStrategy,
    /** Optimize-phase strategy; `null` reuses [strategy]. */
    val optimizeStrategy: SourceDrivenStrategy? = null,
    /** Per-arm switch for the per-move invariant network; off carves a diversity niche for cyclic
     *  definitional encodings whose reified indicators are otherwise search-excluded. */
    val perMoveInvariants: Boolean = true,
) {
    /**
     * How the optimize-phase strategy descends. On a COP the portfolio overlays an `objective ≤ incumbent` ratchet
     * on a [FeasibleDescent.RatchetAsConstraint] recipe, so every recipe optimizes.
     */
    val feasibleDescent: FeasibleDescent
        get() = (optimizeStrategy ?: strategy).feasibleDescent

    // A search of this recipe over a model whose candidates `completion` decides, without the per-move invariants.
    @InternalKlauseApi
    fun engine(
        model: LocalSearchModel,
        completion: CandidateCompletion?,
        tuning: LocalSearchTuning,
        continuousSupport: ContinuousLocalSupport? = null,
    ): LocalSearchEngine = LocalSearchEngine(
        model,
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        completion = completion,
        tuning = tuning,
        continuousSupport = continuousSupport,
    )

    // The same search over a finite problem.
    @InternalKlauseApi
    fun solver(
        problem: BakedProblem,
        completion: CandidateCompletion?,
        tuning: LocalSearchTuning,
        continuousSupport: ContinuousLocalSupport? = null,
    ): LocalSearchSolver = LocalSearchSolver(
        problem,
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        completion = completion,
    ).withTuning(tuning).withContinuousSupport(continuousSupport)
}
