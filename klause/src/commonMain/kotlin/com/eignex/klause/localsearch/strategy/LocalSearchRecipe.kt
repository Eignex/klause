package com.eignex.klause.localsearch.strategy

import com.eignex.klause.localsearch.CandidateCompletion
import com.eignex.klause.localsearch.LocalSearchEngine
import com.eignex.klause.localsearch.LocalSearchModel
import com.eignex.klause.localsearch.LocalSearchSolver
import com.eignex.klause.localsearch.LocalSearchTuning
import com.eignex.klause.localsearch.RestartPolicy
import com.eignex.klause.localsearch.acceptance.AcceptanceRule
import com.eignex.klause.localsearch.movesource.ConfiguredSource
import com.eignex.klause.localsearch.schedule.Schedule
import com.eignex.klause.localsearch.scoring.MoveScoring
import com.eignex.klause.propagation.BakedProblem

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
    /** Per-arm switch for implicit-solving feasible init on every restart, paired with a CBLS whose
     *  `implicitStructuredCap > 0`. */
    val seedImplicitOnRestart: Boolean = false,
) {
    /**
     * How the optimize-phase strategy descends. On a COP the portfolio overlays an `objective ≤ incumbent` ratchet
     * on a [FeasibleDescent.RatchetAsConstraint] recipe, so every recipe optimizes.
     */
    val feasibleDescent: FeasibleDescent
        get() = (optimizeStrategy ?: strategy).feasibleDescent

    // A search of this recipe over a model whose candidates `completion` decides, without the per-move invariants.
    internal fun engine(
        model: LocalSearchModel,
        completion: CandidateCompletion?,
        tuning: LocalSearchTuning,
    ): LocalSearchEngine = LocalSearchEngine(
        model,
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        seedImplicitOnRestart = seedImplicitOnRestart,
        completion = completion,
        tuning = tuning,
    )

    // The same search over a finite problem.
    internal fun solver(
        problem: BakedProblem,
        completion: CandidateCompletion?,
        tuning: LocalSearchTuning,
    ): LocalSearchSolver = LocalSearchSolver(
        problem,
        strategy = strategy,
        optimizeStrategy = optimizeStrategy,
        seedImplicitOnRestart = seedImplicitOnRestart,
        completion = completion,
    ).withTuning(tuning)

    // One axis edit rewrites both strategies consistently.
    private inline fun mapStrategies(transform: (SourceDrivenStrategy) -> SourceDrivenStrategy): LocalSearchRecipe =
        LocalSearchRecipe(
            label,
            transform(strategy),
            optimizeStrategy?.let(transform),
            perMoveInvariants,
            seedImplicitOnRestart,
        )

    /** A copy whose configured move sources are [transform]ed. */
    fun withSources(transform: (List<ConfiguredSource>) -> List<ConfiguredSource>): LocalSearchRecipe =
        mapStrategies { it.copy(sources = transform(it.sources)) }

    /** A copy whose scoring axis is replaced. */
    fun withScoring(scoring: MoveScoring): LocalSearchRecipe = mapStrategies { it.copy(scoring = scoring) }

    /** A copy whose acceptance axis is replaced. */
    fun withAcceptance(acceptance: AcceptanceRule): LocalSearchRecipe = mapStrategies {
        it.copy(
            acceptance = acceptance,
        )
    }

    /** A copy whose restart cadence is replaced. */
    fun withRestart(restart: RestartPolicy): LocalSearchRecipe =
        mapStrategies { it.copy(schedule = it.schedule.copy(restart = restart)) }

    /** A copy whose schedule-axis temperature is replaced. */
    fun withTemperature(temperature: Schedule): LocalSearchRecipe =
        mapStrategies { it.copy(schedule = it.schedule.copy(temperature = temperature)) }
}
