package com.eignex.klause.propagation

import kotlin.time.TimeSource

internal class IntegerPhaseTiming {
    enum class Phase {
        RowNoOp,
        RowDeduction,
        RowConflict,
        RowInterrupted,
        RowReason,
        RowConflictReason,
        Analysis,
        Discovery,
        Qualification,
        QualificationHistoricalBound,
        QualificationProvenance,
        QualificationCombination,
        QualificationRoundedRetry,
        RoundFirstReduction,
        RoundRepeatedReduction,
        RoundReductionUnchanged,
        RoundReductionDeclined,
        RoundSecondCombination,
        RoundSecondViolated,
        RoundSecondNonconflicting,
        RoundSecondUnsupported,
        Reduction,
        DuplicateCheck,
        AssertionCheck,
    }

    private val nanos = LongArray(Phase.entries.size)
    private val calls = LongArray(Phase.entries.size)
    var insideRow = false

    fun record(phase: Phase, start: TimeSource.Monotonic.ValueTimeMark) {
        val index = phase.ordinal
        nanos[index] += start.elapsedNow().inWholeNanoseconds
        count(phase)
    }

    fun count(phase: Phase) {
        calls[phase.ordinal]++
    }

    fun snapshot(): Map<String, Long> = buildMap {
        for (phase in Phase.entries) {
            put("learningIntegerTimed${phase.name}Nanos", nanos[phase.ordinal])
            put("learningIntegerTimed${phase.name}Calls", calls[phase.ordinal])
        }
    }
}

internal inline fun <T> IntegerPhaseTiming?.measure(phase: IntegerPhaseTiming.Phase, action: () -> T): T {
    if (this == null) return action()
    val start = TimeSource.Monotonic.markNow()
    try {
        return action()
    } finally {
        record(phase, start)
    }
}

internal inline fun <T> PropagationState.timeRetainedRowReason(action: () -> T): T =
    integerPhaseTiming?.takeIf { it.insideRow }.measure(IntegerPhaseTiming.Phase.RowReason, action)
