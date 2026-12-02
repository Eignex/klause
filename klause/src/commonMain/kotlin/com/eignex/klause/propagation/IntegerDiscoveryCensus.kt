package com.eignex.klause.propagation

internal class IntegerDiscoveryCensus {
    enum class Outcome {
        Completed, Precondition, Seed, NoFirstEndpoint, NoLaterEndpoint, LostConflict, LimitedWork,
        LimitedAllocation, Overflow, Interrupted,
    }

    enum class Phase { SeedSource, ReasonSearch, HistoricalEndpoint, Combination, Reduction, Assertion }

    enum class Delivery {
        Unread, PrecheckRejected, Prechecked, MappingRejected, Mapped, AdmissionDisabled, Attached,
    }

    private val counts = LongArray(Outcome.entries.size)
    private val outcomeWork = LongArray(Outcome.entries.size)
    private val phaseWork = LongArray(Phase.entries.size)
    private val deliveryCounts = LongArray(Delivery.entries.size)
    private val deliveryWork = LongArray(Delivery.entries.size)

    fun record(outcome: Outcome, work: Long) {
        counts[outcome.ordinal]++
        outcomeWork[outcome.ordinal] += work
    }

    fun record(phase: Phase, work: Long) {
        phaseWork[phase.ordinal] += work
    }

    fun discovered(row: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow, work: Long) {
        row.diagnosticDiscoveryWork = work
        deliveryCounts[Delivery.Unread.ordinal]++
        deliveryWork[Delivery.Unread.ordinal] += work
    }

    fun delivered(row: ConflictAnalyzer.AnalysisResult.LearnedIntegerRow, delivery: Delivery) {
        val previous = row.diagnosticDelivery.ordinal
        if (row.diagnosticDiscoveryWork < 0 || delivery.ordinal <= previous) return
        deliveryCounts[previous]--
        deliveryWork[previous] -= row.diagnosticDiscoveryWork
        deliveryCounts[delivery.ordinal]++
        deliveryWork[delivery.ordinal] += row.diagnosticDiscoveryWork
        row.diagnosticDelivery = delivery
    }

    fun snapshot(): Map<String, Long> = buildMap {
        for (outcome in Outcome.entries) {
            put("learningIntegerDiscoveryOutcome${outcome.name}Count", counts[outcome.ordinal])
            put("learningIntegerDiscoveryOutcome${outcome.name}Work", outcomeWork[outcome.ordinal])
        }
        for (phase in Phase.entries) {
            put("learningIntegerDiscoveryPhase${phase.name}Work", phaseWork[phase.ordinal])
        }
        for (delivery in Delivery.entries) {
            put("learningIntegerDelivery${delivery.name}Count", deliveryCounts[delivery.ordinal])
            put("learningIntegerDelivery${delivery.name}Work", deliveryWork[delivery.ordinal])
        }
    }
}
