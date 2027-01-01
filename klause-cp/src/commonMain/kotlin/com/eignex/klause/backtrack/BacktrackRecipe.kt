package com.eignex.klause.backtrack

import com.eignex.klause.InternalKlauseApi
import com.eignex.klause.engine.SearchEvent

/**
 * A named complete-search recipe: a label plus a factory that builds its [BacktrackParams] for a worker seed
 * and event sink. The complete-search analogue of `LocalSearchRecipe`,
 * the unit a portfolio arm wraps. [build] is a pure factory, so one recipe is safe to reuse across worker slots.
 */
class BacktrackRecipe @InternalKlauseApi constructor(
    @InternalKlauseApi val origin: BacktrackRecipeOrigin?,
    /** External name (CLI / telemetry). */
    val label: String,
    /** Fresh params for a worker on the given seed, wired to emit [SearchEvent]s through the sink. */
    val build: (seed: Long, onEvent: ((SearchEvent) -> Unit)?) -> BacktrackParams,
) {
    /** Build a custom recipe with no catalog identity. */
    constructor(
        label: String,
        build: (seed: Long, onEvent: ((SearchEvent) -> Unit)?) -> BacktrackParams,
    ) : this(null, label, build)
}

@InternalKlauseApi
interface BacktrackRecipeOrigin
