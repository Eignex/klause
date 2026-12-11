package com.eignex.klause.lp.engine

import kotlin.time.TimeSource

internal abstract class SimplexPhaseMonitor {
    abstract val trace: SimplexProgressTrace?
    var coldProbe: ColdLpProbe? = null

    abstract fun sample(phase: SimplexPhase, beta: DoubleArray)

    abstract suspend fun checkpoint(progress: SolveProgress)

    inline fun <T> profiled(phase: SimplexProfilePhase, block: () -> T): T {
        if (coldProbe == null) return profileTrace(phase, block)
        val coldBucket = when (phase) {
            SimplexProfilePhase.FTRAN -> ColdLpBucket.FTRAN
            SimplexProfilePhase.BTRAN -> ColdLpBucket.BTRAN
            SimplexProfilePhase.UPDATE -> ColdLpBucket.UPDATE
            SimplexProfilePhase.REFACTOR -> ColdLpBucket.REFACTOR
            else -> null
        }
        return if (coldBucket == null) profileTrace(phase, block)
        else measureCold(coldBucket) { profileTrace(phase, block) }
    }

    inline fun <T> measureCold(stage: ColdLpBucket, block: () -> T): T {
        val probe = coldProbe ?: return block()
        return probe.measure(stage, block)
    }

    private inline fun <T> profileTrace(phase: SimplexProfilePhase, block: () -> T): T {
        val trace = trace?.takeIf { it.profile } ?: return block()
        val started = TimeSource.Monotonic.markNow()
        val checkpoints = trace.checkpointNanos
        try {
            return block()
        } finally {
            val elapsed = started.elapsedNow().inWholeNanoseconds - (trace.checkpointNanos - checkpoints)
            trace.recordPhase(phase, maxOf(0L, elapsed))
        }
    }
}
