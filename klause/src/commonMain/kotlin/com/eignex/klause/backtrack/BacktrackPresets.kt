package com.eignex.klause.backtrack

import com.eignex.klause.backtrack.selector.IndomainMin
import com.eignex.klause.backtrack.selector.LastConflict
import com.eignex.klause.backtrack.selector.SolutionGuided
import com.eignex.klause.backtrack.selector.Vsids
import com.eignex.klause.solver.result.SearchEvent
import com.eignex.klause.util.ExecutionControl

/**
 * Curated [BacktrackParams] presets: named, ready-to-use configurations that bundle the
 * engine's tuning knobs into a strategy.
 */
object BacktrackPresets {

    /**
     * CDCL preset with VSIDS branching, phase saving and target phasing, LBD-adaptive restarts,
     * a capped three-tier learned-clause database, and binary-resolution clause minimization.
     * Pure-Boolean inprocessing is skipped where it does not apply; the preset supports both
     * satisfaction and optimization.
     *
     * [inprocess] enables clause subsumption, self-subsumption and vivification every
     * [inprocessingCadence] restarts, amortizing their probing cost.
     * [maxLearnedClauses] caps the database; reductions run once it exceeds the cap, whether or not the search
     * restarts.
     * [randomSeed] seeds the RNG, or uses a fresh seed when null.
     * [cancellation] and [onEvent] supply cancellation and observation hooks.
     */
    fun satOptimized(
        randomSeed: Long? = null,
        maxLearnedClauses: Int = 20_000,
        inprocess: Boolean = true,
        inprocessingCadence: Int = 4,
        cancellation: ExecutionControl = ExecutionControl.Never,
        onEvent: ((SearchEvent) -> Unit)? = null,
    ): BacktrackParams = BacktrackParams(
        randomSeed = randomSeed,
        cancellation = cancellation,
        onEvent = onEvent,
    ).copy(
        phaseSaving = true,
        targetPhasing = true,
        adaptiveRestart = true,
        maxLearnedClauses = maxLearnedClauses,
        tieredLearnedDb = true,
        vivification = inprocess,
        subsumption = inprocess,
        inprocessingCadence = inprocessingCadence,
    )

    /**
     * Free-search preset with last-conflict probing over VSIDS, solution-guided value ordering,
     * phase saving, Luby restarts and a capped three-tier learned-clause database.
     *
     * [randomSeed] seeds the RNG, or uses a fresh seed when null.
     * [lubyRestartBase] sets the restart unit.
     * [maxLearnedClauses] caps the database; conflict-scheduled reductions keep it well below the cap.
     * [cancellation] and [onEvent] supply cancellation and observation hooks.
     */
    fun conflictDriven(
        randomSeed: Long? = null,
        lubyRestartBase: Long = 256L,
        maxLearnedClauses: Int = 20_000,
        cancellation: ExecutionControl = ExecutionControl.Never,
        onEvent: ((SearchEvent) -> Unit)? = null,
    ): BacktrackParams = BacktrackParams(
        randomSeed = randomSeed,
        cancellation = cancellation,
        onEvent = onEvent,
    ).copy(
        variableSelector = LastConflict(Vsids()),
        valueSelector = SolutionGuided(IndomainMin),
        phaseSaving = true,
        lubyRestartBase = lubyRestartBase,
        maxLearnedClauses = maxLearnedClauses,
        tieredLearnedDb = true,
    )
}
