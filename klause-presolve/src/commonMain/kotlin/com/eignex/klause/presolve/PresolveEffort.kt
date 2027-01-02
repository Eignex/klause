package com.eignex.klause.presolve

import com.eignex.klause.stats.PresolveEffortStats
import kotlin.time.Duration

/** Capture preparation effort without resetting the shared phase allowance. */
fun PresolveConfig.effortStats(budget: PresolveBudget?, elapsed: Duration): PresolveEffortStats =
    PresolveEffortStats(
        emphasis = emphasis.id,
        abortFraction = abortFraction,
        maxRounds = maxRounds,
        elapsed = elapsed,
        work = budget?.spent(),
        allowance = budget?.effectiveOuterLimit,
        rounds = budget?.rounds,
        passCalls = budget?.passCalls.orEmpty(),
        probeCalls = budget?.probeCalls,
        rootConstructionEntries = budget?.rootConstructionEntries,
        rootPropagationWork = budget?.rootPropagationWork,
        invocations = budget?.invocations.orEmpty(),
        preparationStages = budget?.preparationStages.orEmpty(),
    )
