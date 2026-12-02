package com.eignex.klause.propagation

internal class IntegerDiscoveryCensus {
    enum class Outcome {
        Completed, Precondition, Seed, NoFirstEndpoint, NoLaterEndpoint, LostConflict, LimitedWork,
        LimitedAllocation, Overflow, Interrupted,
    }

    enum class Phase { SeedSource, ReasonSearch, HistoricalEndpoint, Combination, Reduction, Assertion }

    private val counts = LongArray(Outcome.entries.size)
    private val outcomeWork = LongArray(Outcome.entries.size)
    private val phaseWork = LongArray(Phase.entries.size)

    fun record(outcome: Outcome, work: Long) {
        counts[outcome.ordinal]++
        outcomeWork[outcome.ordinal] += work
    }

    fun record(phase: Phase, work: Long) {
        phaseWork[phase.ordinal] += work
    }

    fun snapshot(): Map<String, Long> = buildMap {
        for (outcome in Outcome.entries) {
            put("learningIntegerDiscoveryOutcome${outcome.name}Count", counts[outcome.ordinal])
            put("learningIntegerDiscoveryOutcome${outcome.name}Work", outcomeWork[outcome.ordinal])
        }
        for (phase in Phase.entries) {
            put("learningIntegerDiscoveryPhase${phase.name}Work", phaseWork[phase.ordinal])
        }
    }
}
