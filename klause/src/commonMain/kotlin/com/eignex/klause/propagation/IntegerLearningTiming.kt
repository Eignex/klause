package com.eignex.klause.propagation

import kotlin.time.TimeSource

internal class IntegerLearningTiming {
    enum class Phase {
        Reason, Qualification, Normalization, Endpoint, Combination, Reduction, Assertion,
    }

    private val stageNanos = LongArray(Phase.entries.size)
    private val stageCalls = LongArray(Phase.entries.size)
    var failedDerivationNanos = 0L
    var failedDerivations = 0L
    var derivations = 0L
    var derivationNanos = 0L
    var mappingNanos = 0L
    private var propagationNanos = 0L
    private var idlePropagationNanos = 0L
    private var propagationFires = 0L
    var wordScanNanos = 0L
    var wordScanTerms = 0L
    var wordCoveredFires = 0L
    var wordTighteningNanos = 0L
    var wordTighteningTerms = 0L
    var wordIdleTerms = 0L
    var wordReasonNanos = 0L
    var wordReasons = 0L

    fun start() = TimeSource.Monotonic.markNow()

    fun notePhase(phase: Phase, elapsedNanos: Long) {
        stageNanos[phase.ordinal] += elapsedNanos
        stageCalls[phase.ordinal]++
    }

    fun recordPropagation(elapsedNanos: Long, useful: Boolean) {
        propagationFires++
        propagationNanos += elapsedNanos
        if (!useful) idlePropagationNanos += elapsedNanos
    }

    fun snapshot(): Map<String, Long> = mapOf(
        "learningIntegerTimingDerivationNanos" to derivationNanos,
        "learningIntegerTimingMappingNanos" to mappingNanos,
        "learningIntegerTimingPropagationNanos" to propagationNanos,
        "learningIntegerTimingIdlePropagationNanos" to idlePropagationNanos,
        "learningIntegerTimingPropagationFires" to propagationFires,
        "learningIntegerTimingWordScanNanos" to wordScanNanos,
        "learningIntegerTimingWordScanTerms" to wordScanTerms,
        "learningIntegerTimingWordCoveredFires" to wordCoveredFires,
        "learningIntegerTimingWordTighteningNanos" to wordTighteningNanos,
        "learningIntegerTimingWordTighteningTerms" to wordTighteningTerms,
        "learningIntegerTimingWordIdleTerms" to wordIdleTerms,
        "learningIntegerTimingWordReasonNanos" to wordReasonNanos,
        "learningIntegerTimingWordReasons" to wordReasons,
        "learningIntegerTimingDerivations" to derivations,
        "learningIntegerTimingFailedDerivations" to failedDerivations,
        "learningIntegerTimingFailedDerivationNanos" to failedDerivationNanos,
    ) + buildMap {
        for (phase in Phase.entries) {
            put("learningIntegerTiming" + phase.name + "Nanos", stageNanos[phase.ordinal])
            put("learningIntegerTiming" + phase.name + "Calls", stageCalls[phase.ordinal])
        }
    }
}
